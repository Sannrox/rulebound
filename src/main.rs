//! Command line runner for the contract language. See design/runner.md for the contract.
//!
//! Each command buffers its result as an `Outcome` and nothing is printed until it finishes.
//! Plain text and evidence go to stdout, diagnostics to stderr, and the exit code is 0 for
//! success, 1 for a demonstrated fault, 2 for a usage error and 3 for an unresolved result.

// A program that reaches a panic gets no verdict, so only tests may ask for one. `cargo clippy`
// checks this, a plain build does not. Indexing and `assert!` stay allowed.
#![cfg_attr(
    not(test),
    deny(
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic,
        clippy::unreachable,
        clippy::todo,
        clippy::unimplemented,
        unsafe_code
    )
)]

mod args;
mod checker;
mod hints;
mod int;
mod model;
mod parser;
mod runtime;
mod search;
mod text;
mod verifier;

use std::fmt;
use std::io::{self, Read, Write};
use std::process::ExitCode;

use args::{Command, DEFAULT_BOUND, Invocation};
use model::{Category, Failure, Function, Phase, Program, Span, Value};
use runtime::Runtime;
use search::{Passes, Report, Verdict};
use verifier::{ProofStatus, Unavailable};

/// What a piece of evidence establishes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Checked,
    Proved,
    Counterexample,
    Unresolved,
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Kind::Checked => "checked",
            Kind::Proved => "proved",
            Kind::Counterexample => "counterexample",
            Kind::Unresolved => "unresolved",
        })
    }
}

/// One piece of evidence about one obligation.
#[derive(Debug)]
struct Item {
    kind: Kind,
    obligation: String,
    detail: String,
}

impl Item {
    fn new(kind: Kind, obligation: impl Into<String>, detail: impl Into<String>) -> Item {
        Item {
            kind,
            obligation: obligation.into(),
            detail: detail.into(),
        }
    }

    fn line(&self) -> String {
        let Item {
            kind,
            obligation,
            detail,
        } = self;
        if detail.is_empty() {
            format!("{kind}: {obligation}")
        } else {
            format!("{kind}: {obligation}: {detail}")
        }
    }
}

/// The overall result of a command, which decides the exit code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Ok,
    Fault,
    Unresolved,
}

impl Status {
    fn exit(self) -> ExitCode {
        ExitCode::from(match self {
            Status::Ok => 0,
            Status::Fault => 1,
            Status::Unresolved => 3,
        })
    }
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Status::Ok => "ok",
            Status::Fault => "fault",
            Status::Unresolved => "unresolved",
        })
    }
}

/// Buffered result of a command.
#[derive(Debug, Default)]
struct Outcome {
    items: Vec<Item>,
    /// The answer of a command that has one, such as the result of a run, with the name of its
    /// member in the JSON object. Plain output is the lines of the answer instead of the
    /// evidence.
    extra: Option<(&'static str, String)>,
    /// A line for stderr that changes neither the evidence nor the exit code.
    warning: Option<String>,
}

impl Outcome {
    fn status(&self) -> Status {
        if self
            .items
            .iter()
            .any(|item| item.kind == Kind::Counterexample)
        {
            Status::Fault
        } else if self.items.iter().any(|item| item.kind == Kind::Unresolved) {
            Status::Unresolved
        } else {
            Status::Ok
        }
    }
}

/// Source being processed. While closed arguments are handled, spans map back to the argument.
/// Arguments are parsed behind every program line, argument i behind `starts[i]` lines, so
/// only argument spans fall in the range after the program.
struct Ctx {
    label: String,
    source: String,
    starts: Vec<u32>,
    total: u32,
    in_args: bool,
}

impl Ctx {
    fn location(&self, span: Span) -> String {
        if let Some(first) = self.starts.first()
            && self.in_args
            && *first < span.line
            && span.line <= self.total
        {
            let i = self.starts.partition_point(|start| *start < span.line) - 1;
            return format!("arg {}:{}:{}", i + 1, span.line - self.starts[i], span.col);
        }
        format!("{}:{}:{}", self.label, span.line, span.col)
    }
}

fn load(ctx: &Ctx) -> Result<Program, Failure> {
    let program = parser::parse(&ctx.source)?;
    checker::check(&program)?;
    Ok(program)
}

fn examples_item(rt: &mut Runtime) -> Result<Item, Failure> {
    Ok(Item::new(
        Kind::Checked,
        "examples",
        format!("{} passed", rt.examples()?),
    ))
}

fn lines_in(text: &str) -> u32 {
    u32::try_from(text.matches('\n').count()).unwrap_or(u32::MAX)
}

/// Parses, type checks and evaluates each argument as a closed expression.
fn closed_args(
    ctx: &mut Ctx,
    program: &Program,
    rt: &mut Runtime,
    texts: &[String],
) -> Result<Vec<Value>, Failure> {
    let Some(main) = program.functions.iter().find(|f| &*f.name == "main") else {
        return Err(Failure::fault(
            Phase::Run,
            Category::Name,
            Span::START,
            "no function named main",
        ));
    };
    if texts.len() != main.params.len() {
        let message = format!(
            "main takes {} arguments, got {}",
            main.params.len(),
            texts.len()
        );
        return Err(Failure::fault(
            Phase::Run,
            Category::Type,
            main.span,
            message,
        ));
    }
    ctx.in_args = true;
    ctx.starts.clear();
    let mut line = lines_in(&ctx.source) + 1;
    let mut exprs = Vec::with_capacity(texts.len());
    for text in texts {
        ctx.starts.push(line);
        ctx.total = line + lines_in(text) + 1;
        exprs.push(parser::expression(text, line)?);
        line = ctx.total;
    }
    checker::check_args(program, &exprs)?;
    let values = exprs
        .iter()
        .map(|e| rt.evaluate(e))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.in_args = false;
    Ok(values)
}

/// Runs one optional part. A resource limit becomes unresolved evidence.
fn guarded(
    name: &str,
    work: impl FnOnce() -> Result<Vec<Item>, Failure>,
) -> Result<Vec<Item>, Failure> {
    let detail = match work() {
        Ok(items) => return Ok(items),
        Err(Failure::Fault(diagnostic)) => return Err(Failure::Fault(diagnostic)),
        Err(Failure::Limit(limit)) => format!(
            "{} limit at line {}: {}",
            limit.stage, limit.span.line, limit.message
        ),
        Err(Failure::Resource) => "resource limit reached".to_string(),
    };
    Ok(vec![Item::new(Kind::Unresolved, name, detail)])
}

/// The report of one search as evidence. A search reports `Checked` only when it admitted an
/// input, so a passing search always has a witness. The rows no admitted input took, when the
/// search knows them, follow as a suffix.
fn report_item(r: &Report, prefix: &str) -> Item {
    let name = format!("{prefix} {}", r.function);
    let kind = match r.status {
        Verdict::Checked => Kind::Checked,
        Verdict::Counterexample => Kind::Counterexample,
        Verdict::Unresolved => Kind::Unresolved,
    };
    let mut detail = format!("{} tried, {} admitted. {}", r.tried, r.admitted, r.detail);
    if let Some(untaken) = &r.untaken {
        let lines: Vec<String> = untaken.lines.iter().map(u32::to_string).collect();
        detail.push_str(&format!(
            ". {} of {} rows not taken: {} {}",
            lines.len(),
            untaken.rows,
            if lines.len() == 1 { "line" } else { "lines" },
            lines.join(", ")
        ));
    }
    Item::new(kind, name, detail.trim_matches(text::is_space))
}

/// The source line behind an obligation, quoted, or empty when it is unknown.
fn quoted_line(program: &Program, line: u32) -> String {
    let lines = text::split_lines(&program.source);
    let Some(source) = (line as usize).checked_sub(1).and_then(|i| lines.get(i)) else {
        return String::new();
    };
    let end_col = u32::try_from(source.chars().count()).unwrap_or(u32::MAX - 1) + 1;
    let quoted = text::excerpt(
        &lines,
        Span {
            line,
            col: 1,
            end_line: line,
            end_col,
        },
    );
    if quoted.is_empty() {
        quoted
    } else {
        format!("`{quoted}`: ")
    }
}

/// Proved obligations keep the verifier's note. Unresolved ones also quote their source line.
/// A backend that could not be used leaves one unresolved item that says why.
fn proof_items(program: &Program) -> Vec<Item> {
    let found = match verifier::verify(program) {
        Ok(found) => found,
        Err(Unavailable(why)) => {
            let detail = format!("backend unavailable: {why}");
            return vec![Item::new(Kind::Unresolved, "proof", detail)];
        }
    };
    if found.is_empty() && !program.functions.is_empty() {
        return vec![Item::new(
            Kind::Unresolved,
            "proof",
            "verifier reported no obligations",
        )];
    }
    let item = |e: verifier::Evidence| {
        let name = format!("{} {} (line {})", e.function, e.obligation, e.line);
        match e.status {
            ProofStatus::Proved => Item::new(Kind::Proved, name, e.detail),
            ProofStatus::Unresolved => Item::new(
                Kind::Unresolved,
                name,
                quoted_line(program, e.line) + &e.detail,
            ),
        }
    };
    found.into_iter().map(item).collect()
}

fn cmd_check(ctx: &Ctx) -> Result<Outcome, Failure> {
    let program = load(ctx)?;
    Ok(Outcome {
        items: vec![examples_item(&mut Runtime::new(&program))?],
        ..Outcome::default()
    })
}

fn cmd_run(ctx: &mut Ctx, texts: &[String]) -> Result<Outcome, Failure> {
    let program = load(ctx)?;
    let mut rt = Runtime::new(&program);
    let mut items = vec![examples_item(&mut rt)?];
    let values = closed_args(ctx, &program, &mut rt, texts)?;
    let shown = runtime::display(&rt.call("main", &values)?)?;
    items.push(Item::new(
        Kind::Checked,
        "main",
        "contracts checked for this call",
    ));
    Ok(Outcome {
        items,
        extra: Some(("result", shown)),
        ..Outcome::default()
    })
}

fn cmd_test(ctx: &Ctx, bound: usize) -> Result<Outcome, Failure> {
    let program = load(ctx)?;
    let mut items = vec![examples_item(&mut Runtime::new(&program))?];
    items.extend(guarded("cases", || {
        let reports = search::explore(&program, bound, Passes::All)?;
        Ok(reports.iter().map(|r| report_item(r, "cases")).collect())
    })?);
    Ok(Outcome {
        items,
        ..Outcome::default()
    })
}

/// The proof items as `prove` reports them, given the functions of the program and what the
/// witness searches found. Proofs may be vacuous unless every function has an admitted
/// witness and no search found a counterexample. Otherwise every proved claim is demoted, and
/// its detail is dropped because it would contradict the demotion.
fn vouch(proofs: Vec<Item>, functions: &[Function], reports: &[Report]) -> Vec<Item> {
    let witnessed = |name: &str| {
        reports
            .iter()
            .any(|r| r.admitted > 0 && &*r.function == name)
    };
    let trusted = functions.iter().all(|f| witnessed(&f.name))
        && !reports.iter().any(|r| r.status == Verdict::Counterexample);
    let vouched = |item: Item| {
        if item.kind == Kind::Proved && !trusted {
            let detail = "a function lacks an admitted witness or a counterexample exists, so the proof may be vacuous";
            return Item::new(Kind::Unresolved, item.obligation, detail);
        }
        item
    };
    proofs.into_iter().map(vouched).collect()
}

fn cmd_prove(ctx: &Ctx) -> Result<Outcome, Failure> {
    let program = load(ctx)?;
    let mut items = vec![examples_item(&mut Runtime::new(&program))?];
    let proofs = proof_items(&program);
    let mut reports = Vec::new();
    let found = guarded("witness", || {
        // The normal pass only, so the witness lines stay as they are.
        reports = search::explore(&program, DEFAULT_BOUND, Passes::Normal)?;
        Ok(reports.iter().map(|r| report_item(r, "witness")).collect())
    })?;
    items.extend(vouch(proofs, &program.functions, &reports));
    items.extend(found);
    Ok(Outcome {
        items,
        warning: verifier::version_warning(),
        ..Outcome::default()
    })
}

fn cmd_emit(ctx: &Ctx) -> Result<Outcome, Failure> {
    let program = load(ctx)?;
    let source = verifier::emit(&program).map_err(Failure::Limit)?;
    Ok(Outcome {
        items: Vec::new(),
        extra: Some(("source", source)),
        ..Outcome::default()
    })
}

/// A string as a JSON string literal: ASCII only, everything else as `\uXXXX` escapes.
fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            ' '..='~' | '\x7f' => out.push(c),
            _ => c
                .encode_utf16(&mut [0; 2])
                .iter()
                .for_each(|unit| out.push_str(&format!("\\u{unit:04x}"))),
        }
    }
    out.push('"');
    out
}

/// The one JSON object a command prints: command, status, evidence, then any further members.
fn json_object(
    command: Command,
    status: Status,
    items: &[Item],
    extra: Option<(&str, &str)>,
) -> String {
    let evidence: Vec<String> = items
        .iter()
        .map(|item| {
            let (obligation, kind, detail) = (
                json_string(&item.obligation),
                item.kind,
                json_string(&item.detail),
            );
            format!("{{\"obligation\": {obligation}, \"kind\": \"{kind}\", \"detail\": {detail}}}")
        })
        .collect();
    let extra = extra.map_or(String::new(), |(key, value)| {
        format!(", {}: {}", json_string(key), json_string(value))
    });
    let name = command.name();
    format!(
        "{{\"command\": \"{name}\", \"status\": \"{status}\", \"evidence\": [{}]{extra}}}",
        evidence.join(", ")
    )
}

/// Writes to a standard stream. A closed stream is not an error of the command.
fn emit(mut stream: impl Write, text: &str) {
    drop(
        stream
            .write_all(text.as_bytes())
            .and_then(|()| stream.flush()),
    );
}

fn render(invocation: &Invocation, out: &Outcome) {
    if let Some(warning) = &out.warning {
        emit(io::stderr().lock(), &format!("{warning}\n"));
    }
    let mut text = String::new();
    if invocation.json {
        let extra = out
            .extra
            .as_ref()
            .map(|(key, value)| (*key, value.as_str()));
        text = json_object(invocation.command, out.status(), &out.items, extra) + "\n";
    } else if let Some((_, answer)) = &out.extra {
        text.reserve(answer.len() + 1);
        for line in text::split_lines(answer) {
            text.push_str(line);
            text.push('\n');
        }
    } else {
        out.items
            .iter()
            .for_each(|item| text.push_str(&(item.line() + "\n")));
    }
    emit(io::stdout().lock(), &text);
}

/// Reports a command that ended without an outcome.
fn fail(invocation: &Invocation, status: Status, text: &str) -> ExitCode {
    emit(io::stderr().lock(), &format!("{text}\n"));
    if invocation.json {
        let object = json_object(invocation.command, status, &[], Some(("diagnostic", text)));
        emit(io::stdout().lock(), &format!("{object}\n"));
    }
    status.exit()
}

/// The source text, read as UTF-8 with every line ending turned into a line feed.
fn read_source(file: &str) -> Result<String, String> {
    let bytes = if file == "-" {
        let mut bytes = Vec::new();
        io::stdin().lock().read_to_end(&mut bytes).map(|_| bytes)
    } else {
        std::fs::read(file)
    };
    // The system's reason is shown without the error number the standard library appends.
    let reason = |e: io::Error| {
        let shown = e.to_string();
        let end = if e.raw_os_error().is_some() {
            shown.rfind(" (os error ")
        } else {
            None
        };
        shown[..end.unwrap_or(shown.len())].to_string()
    };
    text::decode(bytes.map_err(reason)?)
}

/// Native stack of the thread that runs a command. Parsing and checking recurse over the
/// source, and comparing, hashing, printing and dropping a value recurse over the value. All
/// of that is bounded by the nesting limits of the parser and the checker, but an unoptimized
/// build needs far more than a default stack to reach those limits. The memory is reserved,
/// not used, until a deep input touches it.
const STACK_BYTES: usize = 1 << 28;

fn main() -> ExitCode {
    let worker = std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(run);
    match worker {
        // A worker that died has already printed why. 101 is what an abnormal end exits with.
        Ok(worker) => worker.join().unwrap_or(ExitCode::from(101)),
        Err(_) => run(),
    }
}

/// Runs the command line and prints its result. Returns the exit code.
fn run() -> ExitCode {
    let argv: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect();
    let invocation = match args::parse(&argv) {
        Ok(invocation) => invocation,
        Err(exit) => {
            emit(io::stdout().lock(), &exit.stdout);
            emit(io::stderr().lock(), &exit.stderr);
            return ExitCode::from(exit.code);
        }
    };
    let label = if invocation.file == "-" {
        "<stdin>".to_string()
    } else {
        invocation.file.clone()
    };
    let source = match read_source(&invocation.file) {
        Ok(source) => source,
        Err(reason) => {
            emit(
                io::stderr().lock(),
                &format!("{label}: cannot read: {reason}\n"),
            );
            return ExitCode::from(2);
        }
    };
    let mut ctx = Ctx {
        label,
        source,
        starts: Vec::new(),
        total: 0,
        in_args: false,
    };
    let outcome = match invocation.command {
        Command::Check => cmd_check(&ctx),
        Command::Run => cmd_run(&mut ctx, &invocation.args),
        Command::Test => cmd_test(&ctx, invocation.bound),
        Command::Prove => cmd_prove(&ctx),
        Command::Emit => cmd_emit(&ctx),
    };
    let label = &ctx.label;
    match outcome {
        Ok(out) => {
            render(&invocation, &out);
            let status = out.status();
            if status != Status::Ok {
                emit(io::stderr().lock(), &format!("{label}: {status}\n"));
            }
            status.exit()
        }
        Err(Failure::Fault(d)) => {
            let text = format!(
                "{}: {} {}: {}",
                ctx.location(d.span),
                d.phase,
                d.category,
                d.message
            );
            fail(&invocation, Status::Fault, &text)
        }
        Err(Failure::Limit(limit)) => {
            let text = format!(
                "{}: {} limit: {}",
                ctx.location(limit.span),
                limit.stage,
                limit.message
            );
            fail(&invocation, Status::Unresolved, &text)
        }
        Err(Failure::Resource) => fail(
            &invocation,
            Status::Unresolved,
            &format!("{label}: resource limit reached"),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report(function: &str, admitted: usize, status: Verdict) -> Report {
        Report {
            function: function.into(),
            tried: 3,
            admitted,
            status,
            detail: String::new(),
            untaken: None,
        }
    }

    #[test]
    fn proofs_stand_only_with_a_witness_for_every_function_and_no_counterexample() {
        let source = "fn main() -> Int\n  when true => 0\nfn helper() -> Int\n  when true => 1\n";
        let program = parser::parse(source).expect("the source parses");
        let proved = "main ensures clause 1 (line 1)";
        let open = "unresolved: helper termination (line 3): the backend ran out of time";
        let vouched = |reports: &[Report]| {
            let proofs = vec![
                Item::new(Kind::Proved, proved, "verified for admitted inputs"),
                Item::new(
                    Kind::Unresolved,
                    "helper termination (line 3)",
                    "the backend ran out of time",
                ),
            ];
            let items = vouch(proofs, &program.functions, reports);
            items.iter().map(Item::line).collect::<Vec<_>>()
        };
        let kept = [
            format!("proved: {proved}: verified for admitted inputs"),
            open.to_string(),
        ];
        let demoted = [
            format!(
                "unresolved: {proved}: a function lacks an admitted witness or a counterexample \
                 exists, so the proof may be vacuous"
            ),
            open.to_string(),
        ];
        let main = report("main", 1, Verdict::Checked);

        let witnessed = [main.clone(), report("helper", 2, Verdict::Checked)];
        assert_eq!(vouched(&witnessed), kept);
        // A counterexample demotes even when every function has an admitted witness.
        let refuted = [main.clone(), report("helper", 2, Verdict::Counterexample)];
        assert_eq!(vouched(&refuted), demoted);
        let unwitnessed = [main.clone(), report("helper", 0, Verdict::Unresolved)];
        assert_eq!(vouched(&unwitnessed), demoted);
        assert_eq!(vouched(&[main]), demoted, "helper was not searched");
        assert_eq!(vouched(&[]), demoted, "the search did not finish");
    }

    /// Splits a source into words, numbers, runs of blanks and single other characters.
    fn pieces(source: &str) -> Vec<&str> {
        let class = |c: char| match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '_' => 1,
            ' ' => 2,
            _ => 0,
        };
        let mut out = Vec::new();
        let mut start = 0;
        let mut last = 0;
        for (at, c) in source.char_indices() {
            let now = class(c);
            if at > start && (now == 0 || now != last) {
                out.push(&source[start..at]);
                start = at;
            }
            last = now;
        }
        out.push(&source[start..]);
        out
    }

    /// Every stage that runs without the backend, on a source nobody wrote. A diagnostic is
    /// as good as a result. How far the source came is returned: 0 for a syntax fault, 1 for
    /// a type fault and 2 beyond.
    fn survives(source: &str) -> usize {
        let Ok(program) = parser::parse(source) else {
            return 0;
        };
        if checker::check(&program).is_err() {
            return 1;
        }
        let _ = Runtime::new(&program).examples();
        let _ = search::explore(&program, 5, Passes::All);
        let _ = verifier::emit(&program);
        2
    }

    /// Parses, checks, runs and translates recorded programs with a few pieces dropped,
    /// doubled, swapped or taken from another program. A panic fails the test and shows the
    /// source. `FUZZ_ROUNDS` and `FUZZ_SEED` start a longer or a different run.
    #[test]
    fn mutated_programs_never_panic() {
        let given = |name: &str, default: u64| {
            std::env::var(name).map_or(default, |v| v.parse().expect("a number"))
        };
        let (rounds, mut state) = (given("FUZZ_ROUNDS", 3000), given("FUZZ_SEED", 1));
        let mut next = move |below: usize| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ (z >> 31)) % below as u64) as usize
        };
        let cases = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/cases");
        let mut sources: Vec<String> = std::fs::read_dir(cases)
            .expect("the recorded cases exist")
            .filter_map(|case| std::fs::read_to_string(case.ok()?.path().join("stdin")).ok())
            .filter(|source| (1..20_000).contains(&source.len()))
            .collect();
        sources.sort();
        sources.dedup();
        let odd = [
            "\n",
            "\n  ",
            "é",
            "\t",
            "\u{0}",
            "99999999999999999999",
            "-",
            "=>",
            "[",
            "{",
        ];
        let work = move || {
            let mut reached = [0; 3];
            for _ in 0..rounds {
                let base = &sources[next(sources.len())];
                let mut parts = pieces(base);
                for _ in 0..=next(3) {
                    let (at, other) = (next(parts.len()), next(parts.len()));
                    match next(6) {
                        0 => parts[at] = "",
                        1 => parts.insert(at, parts[other]),
                        2 => parts.swap(at, other),
                        3 => parts[at] = parts[other],
                        4 => parts.insert(at, odd[next(odd.len())]),
                        _ => {
                            let donor = pieces(&sources[next(sources.len())]);
                            parts[at] = donor[next(donor.len())];
                        }
                    }
                }
                let source = parts.concat();
                match std::panic::catch_unwind(|| survives(&source)) {
                    Ok(stage) => reached[stage] += 1,
                    Err(_) => panic!("this source panics:\n{source}"),
                }
            }
            reached
        };
        let reached = std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn(work)
            .expect("the thread starts")
            .join()
            .expect("no source panics");
        println!("syntax faults, type faults, accepted: {reached:?}");
        assert!(reached.iter().all(|&count| count > 0), "{reached:?}");
    }
}
