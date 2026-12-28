//! Replays the golden cases under tests/golden/cases against the built binary and compares bytes.
//!
//! A case directory holds `args` (one argument per line), optional `stdin`, optional `env`
//! (NAME=VALUE lines), an optional `usage` marker (only the exit code is compared) and the
//! expected `stdout`, `stderr` and `code`. `{ROOT}` stands for the project root.
//!
//! The cases that predate this crate were recorded from the first implementation of the tool,
//! which the crate replaced, so they define the behavior it had to reproduce. Later cases are
//! recorded from the crate.
//!
//! Set GOLDEN_FILTER to a substring to replay only the matching case names.
//!
//! An intended change of behavior, or a new case holding only its inputs, is recorded by running
//! the replay with GOLDEN_BLESS=1. Each differing case then gets its expected files rewritten
//! from the binary, and the run still fails and lists what it rewrote. Read every rewritten file
//! before keeping it, then run again without the variable. A `usage` case differs only by its
//! exit code, so its recorded help text is left alone while the code stays the same.
//!
//! A recording run refuses a case whose verdict changed or whose evidence got less, see
//! `keeps_promise`. It counts proofs and counterexamples and does not compare what they say, so the
//! rewritten files still have to be read. To accept a refused case, such as a program that proves
//! now, look into it, delete its `code` file and record it again.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

const DEADLINE: Duration = Duration::from_secs(600);
const WORKERS: usize = 4;
/// The number of recorded cases. A lost or half written case directory changes it, so a replay
/// cannot pass by finding less to compare. Update it in the change that adds or removes cases.
const RECORDED_CASES: usize = 1819;

/// What one run produced, or what a case expects.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Output {
    stdout: String,
    stderr: String,
    code: i32,
}

struct Case {
    name: String,
    args: Vec<String>,
    stdin: String,
    env: Vec<(String, String)>,
    /// Only the exit code is part of the contract, as for argument errors and help text.
    usage: bool,
    expected: Output,
}

/// Whether this run rewrites expected files instead of only comparing. See the module text.
fn blessing() -> bool {
    std::env::var_os("GOLDEN_BLESS").is_some()
}

/// Rewrites the expected files of one case from what the binary produced.
fn bless(case: &Case, actual: &Output) {
    let dir = root().join("tests/golden/cases").join(&case.name);
    let write = |name: &str, text: &str| {
        fs::write(dir.join(name), text).unwrap_or_else(|e| panic!("{}/{name}: {e}", dir.display()));
    };
    write("stdout", &actual.stdout);
    write("stderr", &actual.stderr);
    write("code", &format!("{}\n", actual.code));
}

/// How many pieces of evidence of this kind an output holds, as text or as JSON.
fn evidence(stdout: &str, kind: &str) -> usize {
    let line = format!("{kind}: ");
    let field = format!("\"kind\": \"{kind}\"");
    stdout.lines().filter(|l| l.starts_with(&line)).count() + stdout.matches(&field).count()
}

/// Whether a recording run may replace this case. The exit code stays, with one exception: `test`
/// and `prove` may find a fault they missed. The proofs and counterexamples do not get fewer, and
/// an answer of `run` stays the same to the byte. A case that goes from unresolved to proved is
/// refused too, since a broken proof step looks the same.
fn keeps_promise(case: &Case, actual: &Output) -> bool {
    let (before, after) = (&case.expected, actual);
    // Recorded for the first time.
    if before.code == -1 {
        return true;
    }
    let code = match (command(case), before.code, after.code) {
        ("test", 0 | 3, 1) | ("prove", 3, 1) => true,
        (_, before, after) => before == after,
    };
    let fewer = |kind| evidence(&after.stdout, kind) < evidence(&before.stdout, kind);
    let answer = command(case) != "run" || before.code != 0 || before.stdout == after.stdout;
    code && answer && !fewer("proved") && !fewer("counterexample")
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn read_optional(path: &Path) -> String {
    if path.exists() {
        read(path)
    } else {
        String::new()
    }
}

fn load(dir: &Path) -> Case {
    let root = root();
    let env = read_optional(&dir.join("env"))
        .lines()
        .filter_map(|line| line.split_once('='))
        .map(|(k, v)| (k.to_string(), v.replace("{ROOT}", &root.to_string_lossy())))
        .collect();
    // A case that is being recorded for the first time has no expected files yet.
    let expected = |name: &str| {
        let path = dir.join(name);
        if blessing() && !path.exists() {
            String::new()
        } else {
            read(&path)
        }
    };
    let code = expected("code");
    // Arguments end at a line feed only, so a carriage return stays part of an argument.
    let args = read(&dir.join("args"));
    Case {
        name: dir
            .file_name()
            .expect("case name")
            .to_string_lossy()
            .into_owned(),
        args: args.strip_suffix('\n').map_or(Vec::new(), |text| {
            text.split('\n').map(str::to_string).collect()
        }),
        stdin: read_optional(&dir.join("stdin")),
        env,
        usage: dir.join("usage").exists(),
        expected: Output {
            stdout: expected("stdout"),
            stderr: expected("stderr"),
            code: match code.trim() {
                "" if blessing() => -1,
                text => text
                    .parse()
                    .unwrap_or_else(|e| panic!("{}: code: {e}", dir.display())),
            },
        },
    }
}

/// Every case directory, in name order. Each must be complete, since `load` fails on a missing file.
fn all_cases() -> Vec<Case> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(root().join("tests/golden/cases"))
        .expect("tests/golden/cases")
        .map(|entry| entry.expect("case entry").path())
        .filter(|path| path.is_dir())
        .collect();
    dirs.sort();
    dirs.iter().map(|dir| load(dir)).collect()
}

/// The command a case runs, or the empty string for an invocation without one.
fn command(case: &Case) -> &str {
    case.args.first().map_or("", String::as_str)
}

/// The cases a replay group compares: those whose command satisfies `wanted` and whose name
/// contains GOLDEN_FILTER. A filter that matches no case at all is an error, not an empty pass.
fn cases(wanted: impl Fn(&str) -> bool) -> Vec<Case> {
    let filter = std::env::var("GOLDEN_FILTER").unwrap_or_default();
    let matching: Vec<Case> = all_cases()
        .into_iter()
        .filter(|case| case.name.contains(&filter))
        .collect();
    assert!(
        !matching.is_empty(),
        "GOLDEN_FILTER={filter:?} matches no golden case"
    );
    matching
        .into_iter()
        .filter(|case| wanted(command(case)))
        .collect()
}

fn run(case: &Case) -> Output {
    let root = root();
    let mut child = Command::new(env!("CARGO_BIN_EXE_rulebound"))
        .args(&case.args)
        .current_dir(&root)
        .env_remove("BACKEND")
        .envs(case.env.iter().map(|(k, v)| (k, v)))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the binary");
    let mut stdin = child.stdin.take().expect("stdin");
    let input = case.stdin.clone();
    // The child may exit without reading, so a failed write is not an error of the case.
    let feeder = thread::spawn(move || drop(stdin.write_all(input.as_bytes())));
    let started = Instant::now();
    let pid = child.id();
    let watchdog = thread::spawn(move || {
        while started.elapsed() < DEADLINE {
            thread::sleep(Duration::from_secs(1));
            if !alive(pid) {
                return;
            }
        }
        drop(Command::new("kill").arg("-9").arg(pid.to_string()).status());
    });
    let done = child.wait_with_output().expect("wait for the binary");
    drop(feeder.join());
    drop(watchdog);
    let scrub =
        |bytes: &[u8]| String::from_utf8_lossy(bytes).replace(&*root.to_string_lossy(), "{ROOT}");
    Output {
        stdout: scrub(&done.stdout),
        stderr: scrub(&done.stderr),
        code: done.status.code().unwrap_or(-1),
    }
}

fn alive(pid: u32) -> bool {
    Command::new("kill")
        .arg("-0")
        .arg(pid.to_string())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

/// The first line where two texts differ, shown for both sides.
fn first_difference(stream: &str, expected: &str, actual: &str) -> Option<String> {
    if expected == actual {
        return None;
    }
    let (mut want, mut got) = (expected.split('\n'), actual.split('\n'));
    let mut line = 1;
    loop {
        match (want.next(), got.next()) {
            (Some(w), Some(g)) if w == g => line += 1,
            (w, g) => {
                // Long lines, such as one JSON object, are shown from shortly before the first differing character.
                let shared = w
                    .unwrap_or("")
                    .chars()
                    .zip(g.unwrap_or("").chars())
                    .take_while(|(a, b)| a == b)
                    .count();
                let skip = shared.saturating_sub(40);
                let show = |side: Option<&str>| {
                    side.map_or("<end>".to_string(), |text| {
                        let part: String = text.chars().skip(skip).take(160).collect();
                        if skip > 0 {
                            format!("col {}: {part:?}", skip + 1)
                        } else {
                            format!("{part:?}")
                        }
                    })
                };
                return Some(format!(
                    "{stream} line {line}: expected {} got {}",
                    show(w),
                    show(g)
                ));
            }
        }
    }
}

/// Every way `actual` departs from what the case expects. Empty means the case passes.
fn differences(usage: bool, expected: &Output, actual: &Output) -> Vec<String> {
    let mut found = Vec::new();
    if expected.code != actual.code {
        found.push(format!(
            "exit code: expected {} got {}",
            expected.code, actual.code
        ));
    }
    if !usage {
        found.extend(first_difference("stdout", &expected.stdout, &actual.stdout));
        found.extend(first_difference("stderr", &expected.stderr, &actual.stderr));
    }
    found
}

/// Replays the cases on a few threads and fails with every departing case listed.
fn replay(group: &str, wanted: impl Fn(&str) -> bool) {
    let cases = cases(wanted);
    let next = Mutex::new(cases.iter());
    let failures = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                loop {
                    let Some(case) = next.lock().expect("case queue").next() else {
                        return;
                    };
                    let actual = run(case);
                    // A usage case compares its exit code only, also when recording. So a
                    // recording run rewrites one only when it is new or its exit code changed, and
                    // then keeps all three files.
                    let mut found = differences(case.usage, &case.expected, &actual);
                    if !found.is_empty() && blessing() {
                        if keeps_promise(case, &actual) {
                            bless(case, &actual);
                        } else {
                            found.insert(
                                0,
                                "NOT REWRITTEN, the verdict or the amount of evidence changed"
                                    .to_string(),
                            );
                        }
                    }
                    if !found.is_empty() {
                        failures.lock().expect("failures").push(format!(
                            "{}\n    {}",
                            case.name,
                            found.join("\n    ")
                        ));
                    }
                }
            });
        }
    });
    let mut failures = failures.into_inner().expect("failures");
    failures.sort();
    // A recording run never passes, so a rewritten expectation cannot go unread.
    let verb = if blessing() {
        "differ and were rewritten from the binary unless marked, read them"
    } else {
        "differ"
    };
    assert!(
        failures.is_empty(),
        "{group}: {} of {} golden cases {verb}\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
    assert!(
        !cases.is_empty() || std::env::var("GOLDEN_FILTER").is_ok(),
        "{group}: no golden cases found"
    );
}

/// Every case directory is complete and none went missing, whatever GOLDEN_FILTER says. The five
/// replay groups split the cases by command, so together they compare each case exactly once.
#[test]
fn every_recorded_case_is_present_and_complete() {
    let all = all_cases();
    assert_eq!(
        all.len(),
        RECORDED_CASES,
        "the number of case directories changed"
    );
    for name in COMMANDS {
        assert!(
            all.iter().any(|case| command(case) == name),
            "no recorded case runs {name}"
        );
    }
    assert!(
        all.iter().any(|case| !COMMANDS.contains(&command(case))),
        "no recorded case runs without a command"
    );
}

const COMMANDS: [&str; 5] = ["check", "run", "test", "emit", "prove"];

#[test]
fn check_and_run_cases_match_the_recording() {
    replay("check and run", |command| {
        command == "check" || command == "run"
    });
}

#[test]
fn test_cases_match_the_recording() {
    replay("test", |command| command == "test");
}

#[test]
fn emit_cases_match_the_recording() {
    replay("emit", |command| command == "emit");
}

#[test]
fn prove_cases_match_the_recording() {
    assert_backend_found();
    replay("prove", |command| command == "prove");
}

/// Stops the prove replay with one message when no backend is installed, since every case
/// would then differ and read like a changed verdict.
fn assert_backend_found() {
    let probe = Case {
        args: vec!["prove".into(), "-".into()],
        stdin: "fn main(n: Int) -> Int\n  ensures result == n\n  when true => n\n".into(),
        name: "backend probe".into(),
        env: Vec::new(),
        usage: false,
        expected: Output {
            stdout: String::new(),
            stderr: String::new(),
            code: 0,
        },
    };
    let output = run(&probe);
    assert!(
        !output.stdout.contains("no verification backend found"),
        "the prove cases need the proof backend, see STATUS.md: {}",
        output.stdout.trim()
    );
}

#[test]
fn other_invocations_match_the_recording() {
    replay("other", |command| !COMMANDS.contains(&command));
}

/// A clean replay means nothing unless the comparison can fail, so each kind of planted difference must be reported.
#[test]
fn a_planted_difference_is_reported() {
    let expected = Output {
        stdout: "a\nb\n".into(),
        stderr: "warn\n".into(),
        code: 0,
    };
    assert!(differences(false, &expected, &expected).is_empty());

    let stdout = Output {
        stdout: "a\nB\n".into(),
        ..expected.clone()
    };
    assert_eq!(
        differences(false, &expected, &stdout),
        ["stdout line 2: expected \"b\" got \"B\""]
    );

    let truncated = Output {
        stdout: "a\n".into(),
        ..expected.clone()
    };
    assert_eq!(
        differences(false, &expected, &truncated),
        ["stdout line 2: expected \"b\" got \"\""]
    );

    let stderr = Output {
        stderr: "warn \n".into(),
        ..expected.clone()
    };
    assert_eq!(differences(false, &expected, &stderr).len(), 1);

    let code = Output {
        code: 3,
        ..expected.clone()
    };
    assert_eq!(
        differences(false, &expected, &code),
        ["exit code: expected 0 got 3"]
    );

    // A usage case still pins the exit code, and only that.
    assert!(differences(true, &expected, &stdout).is_empty());
    assert_eq!(differences(true, &expected, &code).len(), 1);
}

/// Each kind of loss a recording run must refuse, and what it may accept.
#[test]
fn recording_refuses_a_changed_verdict() {
    let output = |stdout: &str, code| Output {
        stdout: stdout.into(),
        stderr: String::new(),
        code,
    };
    let keeps = |command: &str, before: Output, after: Output| {
        let case = Case {
            name: "planted".into(),
            args: vec![command.into(), "-".into()],
            stdin: String::new(),
            env: Vec::new(),
            usage: false,
            expected: before,
        };
        keeps_promise(&case, &after)
    };
    for (command, before, after) in [
        ("prove", 0, 3),
        ("prove", 0, 1),
        ("prove", 1, 3),
        ("prove", 1, 0),
        ("test", 1, 0),
        ("test", 0, 3),
        ("check", 0, 1),
        ("check", 1, 0),
        ("run", 1, 0),
        ("run", 0, 3),
        ("emit", 0, 3),
        ("prove", 3, 101),
        ("prove", 3, 0),
        ("test", 3, 0),
        ("check", 3, 0),
    ] {
        assert!(
            !keeps(command, output("", before), output("", after)),
            "{command} {before} to {after} was allowed"
        );
    }
    assert!(!keeps("run", output("1\n", 0), output("2\n", 0)));
    for (command, code, before, after) in [
        ("prove", 0, "proved: a: x\nproved: b: x\n", "proved: a: x\n"),
        (
            "test",
            1,
            "counterexample: a\ncounterexample: b\n",
            "counterexample: a\n",
        ),
        (
            "prove",
            0,
            r#"[{"kind": "proved"},{"kind": "proved"}]"#,
            r#"[{"kind": "proved"}]"#,
        ),
    ] {
        assert!(!keeps(command, output(before, code), output(after, code)));
        assert!(keeps(command, output(after, code), output(before, code)));
    }

    for (command, before, after) in [
        ("prove", 3, 1),
        ("test", 0, 1),
        ("test", 3, 1),
        ("check", 0, 0),
        ("prove", -1, 3),
    ] {
        assert!(
            keeps(command, output("old\n", before), output("new\n", after)),
            "{command} {before} to {after} was refused"
        );
    }
}
