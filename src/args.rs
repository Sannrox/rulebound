//! Command line parsing.
//!
//! Which invocations are accepted is part of the recorded behavior: options may be
//! abbreviated to any unambiguous prefix, an option value may be attached with `=`, `--`
//! ends option parsing, an argument such as `-5` is a value and not an option, and the
//! first help or version request wins over later errors. The scan has two passes: every
//! argument is first classified as an option or a value, then values and options are
//! consumed alternately from left to right.

use crate::text;

pub const VERSION: &str = "rulebound 0.1";
pub const DEFAULT_BOUND: usize = 500;

/// More decimal digits than this are refused when reading a number.
const MAX_NUMBER_DIGITS: usize = 4300;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Command {
    Check,
    Run,
    Test,
    Prove,
    Emit,
}

impl Command {
    const ALL: [Command; 5] = [
        Command::Check,
        Command::Run,
        Command::Test,
        Command::Prove,
        Command::Emit,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Command::Check => "check",
            Command::Run => "run",
            Command::Test => "test",
            Command::Prove => "prove",
            Command::Emit => "emit",
        }
    }

    fn summary(self) -> &'static str {
        match self {
            Command::Check => "types and examples",
            Command::Run => "evaluate main on closed arguments",
            Command::Test => "examples plus bounded generated cases",
            Command::Prove => "proof report and witnesses",
            Command::Emit => "write verifier source to stdout",
        }
    }
}

/// A complete, valid command line.
#[derive(Debug, PartialEq, Eq)]
pub struct Invocation {
    pub command: Command,
    /// Source file, or `-` for standard input.
    pub file: String,
    /// Closed expressions passed to main, for `run`.
    pub args: Vec<String>,
    pub json: bool,
    /// Search bound, for `test`.
    pub bound: usize,
}

/// A command line that ends the process without running a command: help, version or a usage error.
#[derive(Debug, PartialEq, Eq)]
pub struct Exit {
    pub code: u8,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Opt {
    Help,
    Version,
    Json,
    Bound,
}

impl Opt {
    fn takes_value(self) -> bool {
        match self {
            Opt::Bound => true,
            Opt::Help | Opt::Version | Opt::Json => false,
        }
    }
}

/// A positional argument and how many values it takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Positional {
    /// The command name with everything after it, options included.
    Command,
    /// Exactly one value.
    File,
    /// Any number of values.
    Args,
}

const ROOT_OPTIONS: [(&str, Opt); 3] = [
    ("-h", Opt::Help),
    ("--help", Opt::Help),
    ("--version", Opt::Version),
];
const COMMAND_OPTIONS: [(&str, Opt); 5] = [
    ("-h", Opt::Help),
    ("--help", Opt::Help),
    ("--json", Opt::Json),
    ("--version", Opt::Version),
    ("--bound", Opt::Bound),
];

/// One level of the command line: the program itself or one command.
struct Level {
    command: Option<Command>,
    options: &'static [(&'static str, Opt)],
}

/// One way to read an argument as an option.
struct Reading {
    /// The option meant, absent when the argument only looks like an option.
    opt: Option<Opt>,
    option: String,
    /// The value was attached with `=`.
    assigned: bool,
    /// A value attached to the option, as in `--bound=5`.
    value: Option<String>,
}

/// What the options and values of one level said so far.
#[derive(Default)]
struct Found {
    file: Option<String>,
    args: Option<Vec<String>>,
    json: bool,
    bound: Option<usize>,
    /// The command level, once the command name was read.
    invocation: Option<Invocation>,
}

impl Level {
    fn usage(&self) -> String {
        match self.command {
            None => {
                "usage: rulebound [-h] [--version] {check,run,test,prove,emit} ...\n".to_string()
            }
            Some(command) => {
                let extra = match command {
                    Command::Run => " [ARG ...]",
                    Command::Test => " [--bound BOUND]",
                    Command::Check | Command::Prove | Command::Emit => "",
                };
                format!(
                    "usage: rulebound {} [-h] [--json] [--version] FILE{extra}\n",
                    command.name()
                )
            }
        }
    }

    fn help(&self) -> String {
        let mut out = self.usage();
        match self.command {
            None => {
                out.push_str("\nContract language runner\n\ncommands:\n");
                for command in Command::ALL {
                    out.push_str(&format!("  {:<8}{}\n", command.name(), command.summary()));
                }
                out.push_str("\noptions:\n  -h, --help  show this help message and exit\n  --version   show the version and exit\n");
            }
            Some(command) => {
                out.push_str(&format!(
                    "\n{}\n\narguments:\n  FILE        source file, or - for stdin\n",
                    command.summary()
                ));
                if command == Command::Run {
                    out.push_str("  ARG         closed expression passed to main\n");
                }
                out.push_str("\noptions:\n  -h, --help  show this help message and exit\n  --json      print one JSON object\n");
                out.push_str("  --version   show the version and exit\n");
                if command == Command::Test {
                    out.push_str("  --bound BOUND  search bound\n");
                }
            }
        }
        out
    }

    fn error(&self, message: &str) -> Exit {
        let name = self
            .command
            .map_or(String::new(), |command| format!(" {}", command.name()));
        Exit {
            code: 2,
            stdout: String::new(),
            stderr: format!("{}rulebound{name}: error: {message}\n", self.usage()),
        }
    }

    fn options(&self) -> impl Iterator<Item = (&'static str, Opt)> {
        let bound = self.command == Some(Command::Test);
        self.options
            .iter()
            .copied()
            .filter(move |(_, opt)| bound || *opt != Opt::Bound)
    }

    fn option(&self, text: &str) -> Option<Opt> {
        self.options()
            .find(|(known, _)| *known == text)
            .map(|(_, opt)| opt)
    }

    /// Every way to read `arg` as an option of this level, or nothing when it is a value.
    fn readings(&self, arg: &str) -> Option<Vec<Reading>> {
        let mut chars = arg.chars();
        if chars.next() != Some('-') {
            return None;
        }
        let reading = |opt, option: &str, assigned, value: Option<&str>| Reading {
            opt,
            option: option.to_string(),
            assigned,
            value: value.map(str::to_string),
        };
        if let Some(opt) = self.option(arg) {
            return Some(vec![reading(Some(opt), arg, false, None)]);
        }
        let second = chars.next()?;
        let (prefix, value) = match arg.split_once('=') {
            Some((prefix, value)) => (prefix, Some(value)),
            None => (arg, None),
        };
        if value.is_some()
            && let Some(opt) = self.option(prefix)
        {
            return Some(vec![reading(Some(opt), prefix, true, value)]);
        }
        // A long option may be shortened to a prefix. A short option may carry its value or further
        // short options.
        let short_len = 1 + second.len_utf8();
        let mut found = Vec::new();
        for (known, opt) in self.options() {
            if second != '-' && known == &arg[..short_len] {
                found.push(reading(Some(opt), known, false, Some(&arg[short_len..])));
            } else if known.starts_with(prefix) {
                found.push(reading(Some(opt), known, value.is_some(), value));
            }
        }
        if !found.is_empty() {
            return Some(found);
        }
        let number_like = chars
            .next()
            .filter(|_| second == '.')
            .or(Some(second))
            .is_some_and(|c| text::decimal_digit(c).is_some());
        if number_like || arg.contains(' ') {
            return None;
        }
        Some(vec![reading(None, arg, false, None)])
    }

    /// Scans the arguments of this level. Values the level cannot place are returned as leftovers.
    fn scan(&self, args: &[String], found: &mut Found) -> Result<Vec<String>, Exit> {
        // 'O' marks an option, 'A' a value and '-' the `--` that ends option parsing.
        let mut pattern = Vec::with_capacity(args.len());
        let mut readings: Vec<Option<Vec<Reading>>> = Vec::with_capacity(args.len());
        let mut options_ended = false;
        for arg in args {
            let read = if options_ended || arg == "--" {
                None
            } else {
                self.readings(arg)
            };
            pattern.push(if read.is_some() {
                b'O'
            } else if arg == "--" && !options_ended {
                b'-'
            } else {
                b'A'
            });
            options_ended |= arg == "--";
            readings.push(read);
        }
        let mut positionals: &[Positional] = match self.command {
            None => &[Positional::Command],
            Some(Command::Run) => &[Positional::File, Positional::Args],
            Some(Command::Check | Command::Test | Command::Prove | Command::Emit) => {
                &[Positional::File]
            }
        };
        let mut leftovers = Vec::new();
        let last_option = pattern.iter().rposition(|kind| *kind == b'O');
        let mut at = 0;
        while last_option.is_some_and(|last| at <= last) {
            let next_option = at
                + pattern[at..]
                    .iter()
                    .position(|kind| *kind == b'O')
                    .unwrap_or(0);
            if at != next_option {
                let end =
                    self.place(args, &pattern, at, &mut positionals, found, &mut leftovers)?;
                let placed = end > at;
                at = end;
                if placed {
                    continue;
                }
            }
            if pattern[at] != b'O' {
                leftovers.extend_from_slice(&args[at..next_option]);
                at = next_option;
            }
            at = self.take_option(
                args,
                &pattern,
                at,
                readings[at].as_deref().unwrap_or_default(),
                found,
                &mut leftovers,
            )?;
        }
        let end = self.place(args, &pattern, at, &mut positionals, found, &mut leftovers)?;
        leftovers.extend_from_slice(&args[end..]);
        if found.file.is_none() && found.invocation.is_none() {
            let missing = if self.command.is_some() {
                "FILE"
            } else {
                "command"
            };
            return Err(self.error(&format!("the following arguments are required: {missing}")));
        }
        Ok(leftovers)
    }

    /// Gives the values starting at `start` to as many of the remaining positionals as they
    /// satisfy. Returns the index after the last value placed.
    fn place(
        &self,
        args: &[String],
        pattern: &[u8],
        start: usize,
        positionals: &mut &[Positional],
        found: &mut Found,
        leftovers: &mut Vec<String>,
    ) -> Result<usize, Exit> {
        let counts = match_positionals(positionals, &pattern[start..]);
        let mut at = start;
        for (positional, count) in positionals.iter().zip(&counts) {
            let mut values = args[at..at + count].to_vec();
            // The first `--` only separates. The command keeps one that follows its name for its
            // own level.
            let separator = match positional {
                Positional::Command => pattern.get(at) == Some(&b'-'),
                Positional::File | Positional::Args => pattern[at..at + count].contains(&b'-'),
            };
            if separator && let Some(i) = values.iter().position(|value| value == "--") {
                values.remove(i);
            }
            at += count;
            match positional {
                Positional::File => found.file = values.pop(),
                Positional::Args => found.args = Some(values),
                Positional::Command => {
                    let name = values.first().map_or("", String::as_str);
                    let Some(command) = Command::ALL
                        .into_iter()
                        .find(|command| command.name() == name)
                    else {
                        let message =
                            format!("argument command: invalid choice: {}", text::quoted(name));
                        return Err(self.error(&message));
                    };
                    let level = Level {
                        command: Some(command),
                        options: &COMMAND_OPTIONS,
                    };
                    let mut inner = Found::default();
                    leftovers.extend(level.scan(&values[1..], &mut inner)?);
                    found.invocation = Some(Invocation {
                        command,
                        file: inner.file.unwrap_or_default(),
                        args: inner.args.unwrap_or_default(),
                        json: inner.json,
                        bound: inner.bound.unwrap_or(DEFAULT_BOUND),
                    });
                }
            }
        }
        *positionals = &positionals[counts.len()..];
        Ok(at)
    }

    /// Acts on the option at `start`. Returns the index after the option and its value.
    fn take_option(
        &self,
        args: &[String],
        pattern: &[u8],
        start: usize,
        readings: &[Reading],
        found: &mut Found,
        leftovers: &mut Vec<String>,
    ) -> Result<usize, Exit> {
        let [reading] = readings else {
            let matches: Vec<&str> = readings
                .iter()
                .map(|reading| reading.option.as_str())
                .collect();
            let message = format!(
                "ambiguous option: {} could match {}",
                args[start],
                matches.join(", ")
            );
            return Err(self.error(&message));
        };
        let ignored = |value: &str| {
            self.error(&format!(
                "ignored explicit argument {}",
                text::quoted(value)
            ))
        };
        let (mut opt, mut option, mut assigned) =
            (reading.opt, reading.option.clone(), reading.assigned);
        let mut value = reading.value.clone();
        let mut actions: Vec<(Opt, Option<String>)> = Vec::new();
        let stop = loop {
            let Some(known) = opt else {
                leftovers.push(args[start].clone());
                return Ok(start + 1);
            };
            let Some(attached) = value.take() else {
                // No attached value: an option that needs one takes the next argument.
                if !known.takes_value() {
                    actions.push((known, None));
                    break start + 1;
                }
                if pattern.get(start + 1) != Some(&b'A') {
                    return Err(self.error(&format!("argument {option}: expected one argument")));
                }
                actions.push((known, Some(args[start + 1].clone())));
                break start + 2;
            };
            if known.takes_value() {
                actions.push((known, Some(attached)));
                break start + 1;
            }
            // A short option without a value may be followed by more short options in the same
            // argument.
            let Some(next) = attached
                .chars()
                .next()
                .filter(|_| !option.starts_with("--"))
            else {
                return Err(ignored(&attached));
            };
            if assigned || next == '-' {
                return Err(ignored(&attached));
            }
            actions.push((known, None));
            option = format!("-{next}");
            let Some(following) = self.option(&option) else {
                leftovers.push(format!("-{attached}"));
                break start + 1;
            };
            opt = Some(following);
            let rest = &attached[next.len_utf8()..];
            (assigned, value) = match rest.strip_prefix('=') {
                _ if rest.is_empty() => (false, None),
                Some(after) => (true, Some(after.to_string())),
                None => (false, Some(rest.to_string())),
            };
        };
        for (known, given) in actions {
            match known {
                Opt::Help => {
                    return Err(Exit {
                        code: 0,
                        stdout: self.help(),
                        stderr: String::new(),
                    });
                }
                Opt::Version => {
                    return Err(Exit {
                        code: 0,
                        stdout: format!("{VERSION}\n"),
                        stderr: String::new(),
                    });
                }
                Opt::Json => found.json = true,
                Opt::Bound => {
                    let parsed = positive(given.as_deref().unwrap_or_default());
                    found.bound = Some(
                        parsed.map_err(|why| self.error(&format!("argument --bound: {why}")))?,
                    );
                }
            }
        }
        Ok(stop)
    }
}

/// How many values each positional takes from the start of `pattern`, for the longest run
/// of positionals the values satisfy. A positional left without values just before an
/// option is not counted, so it can still take values after that option.
fn match_positionals(positionals: &[Positional], pattern: &[u8]) -> Vec<usize> {
    let run = |from: usize, accepted: &[u8]| {
        pattern[from..]
            .iter()
            .take_while(|kind| accepted.contains(kind))
            .count()
    };
    for wanted in (1..=positionals.len()).rev() {
        let mut counts = Vec::with_capacity(wanted);
        let mut at = 0;
        for positional in &positionals[..wanted] {
            let start = at;
            if *positional != Positional::Args {
                at += run(at, b"-");
                if pattern.get(at) != Some(&b'A') {
                    break;
                }
                at += 1;
            }
            at += run(
                at,
                match positional {
                    Positional::Command => b"-AO",
                    Positional::File => b"-",
                    Positional::Args => b"A-",
                },
            );
            counts.push(at - start);
        }
        if counts.len() == wanted {
            if pattern.get(at) == Some(&b'O') {
                while counts.last() == Some(&0) {
                    counts.pop();
                }
            }
            return counts;
        }
    }
    Vec::new()
}

/// Reads a search bound: a decimal integer of at least 1. Values too large to count to are capped.
fn positive(text: &str) -> Result<usize, String> {
    let not_an_integer = || format!("not an integer: {}", text::quoted(text));
    let body = text.trim_matches(text::is_space);
    let digits = body.strip_prefix(['+', '-']).unwrap_or(body);
    let mut value: usize = 0;
    let mut count = 0;
    // An underscore may only separate two digits.
    let mut after_digit = false;
    for c in digits.chars() {
        match text::decimal_digit(c) {
            Some(digit) => {
                value = value.saturating_mul(10).saturating_add(usize::from(digit));
                count += 1;
                after_digit = true;
            }
            None if c == '_' && after_digit => after_digit = false,
            None => return Err(not_an_integer()),
        }
    }
    if !after_digit || count > MAX_NUMBER_DIGITS {
        return Err(not_an_integer());
    }
    if value < 1 || body.starts_with('-') {
        return Err("must be at least 1".to_string());
    }
    Ok(value)
}

/// Reads the arguments after the program name.
pub fn parse(args: &[String]) -> Result<Invocation, Exit> {
    let root = Level {
        command: None,
        options: &ROOT_OPTIONS,
    };
    let mut found = Found::default();
    let leftovers = root.scan(args, &mut found)?;
    if !leftovers.is_empty() {
        return Err(root.error(&format!("unrecognized arguments: {}", leftovers.join(" "))));
    }
    found
        .invocation
        .ok_or_else(|| root.error("the following arguments are required: command"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_line(line: &[&str]) -> Result<Invocation, Exit> {
        parse(&line.iter().map(|arg| arg.to_string()).collect::<Vec<_>>())
    }

    fn code(line: &[&str]) -> u8 {
        parse_line(line).map_or_else(|exit| exit.code, |_| 0)
    }

    #[test]
    fn options_and_values_mix() {
        let run = parse_line(&["run", "f.rule", "--json", "[1]", "-5"]).unwrap();
        assert_eq!(
            (run.command, run.file.as_str(), run.json),
            (Command::Run, "f.rule", true)
        );
        assert_eq!(run.args, ["[1]", "-5"]);
        // A value list that already took values does not resume after an option.
        assert_eq!(code(&["run", "f.rule", "1", "--json", "2"]), 2);
        assert_eq!(
            parse_line(&["run", "f.rule", "--", "-x"]).unwrap().args,
            ["-x"]
        );
        assert_eq!(
            parse_line(&["run", "f.rule", "-x + 1"]).unwrap().args,
            ["-x + 1"]
        );
        assert_eq!(code(&["run", "f.rule", "-x"]), 2);
    }

    #[test]
    fn long_options_shorten_to_unambiguous_prefixes() {
        assert!(parse_line(&["check", "-", "--js"]).unwrap().json);
        assert_eq!(parse_line(&["test", "-", "--b=7"]).unwrap().bound, 7);
        assert_eq!(parse_line(&["test", "-", "--bound", "9"]).unwrap().bound, 9);
        assert_eq!(code(&["check", "-", "--bound", "9"]), 2);
        assert_eq!(code(&["check", "-", "--json=1"]), 2);
    }

    #[test]
    fn help_and_version_end_the_scan_before_later_errors() {
        let version = parse_line(&["check", "--version", "--nope"]).unwrap_err();
        assert_eq!(
            (version.code, version.stdout.as_str()),
            (0, "rulebound 0.1\n")
        );
        assert_eq!(code(&["--json", "check", "-h"]), 0);
        assert_eq!(code(&["-hx"]), 0);
        assert_eq!(code(&["-h=1"]), 2);
        assert_eq!(code(&["--nope", "check", "-"]), 2);
        assert_eq!(code(&[]), 2);
        assert_eq!(code(&["frobnicate"]), 2);
    }

    #[test]
    fn bound_is_a_positive_decimal_integer() {
        assert_eq!(positive(" +1_000 "), Ok(1000));
        assert_eq!(positive("٣"), Ok(3));
        assert_eq!(positive(&"9".repeat(40)), Ok(usize::MAX));
        assert_eq!(positive("0"), Err("must be at least 1".to_string()));
        assert_eq!(positive("-5"), Err("must be at least 1".to_string()));
        assert_eq!(positive("1__0"), Err("not an integer: '1__0'".to_string()));
        assert_eq!(positive("x"), Err("not an integer: 'x'".to_string()));
        assert!(positive(&"1".repeat(4301)).is_err());
    }
}
