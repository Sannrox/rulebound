//! Keeps README.md and GUIDE.md true by running what they show.
//!
//! The words after the opening fence say what a block claims:
//! - `rule proves`: `test` and `prove` both pass.
//! - `rule fault`: `test` finds a fault.
//! - `rule open`: `test` passes and `prove` leaves it unresolved.
//! - `rule from FILE`: the text stands in that file.
//! - `text from COMMAND FILE`: the text stands in what the command prints.
//!
//! A block without such words is not run, apart from lines that start with the built binary.
//! Programs go in through stdin, so nothing is written to disk.

use std::io::Write;
use std::process::{Command, Stdio};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const BINARY: &str = "target/release/rulebound ";

struct Block {
    /// The document and line of the opening fence.
    at: String,
    claim: String,
    text: String,
}

fn read(file: &str) -> String {
    std::fs::read_to_string(format!("{ROOT}/{file}")).unwrap_or_else(|e| panic!("{file}: {e}"))
}

fn blocks(file: &str) -> Vec<Block> {
    let mut found = Vec::new();
    let mut open: Option<Block> = None;
    for (index, line) in read(file).lines().enumerate() {
        match (line.strip_prefix("```"), &mut open) {
            (Some(claim), None) => {
                open = Some(Block {
                    at: format!("{file}:{}", index + 1),
                    claim: claim.to_string(),
                    text: String::new(),
                });
            }
            (Some(_), Some(_)) => found.extend(open.take()),
            (None, Some(block)) => {
                block.text.push_str(line);
                block.text.push('\n');
            }
            (None, None) => {}
        }
    }
    assert!(open.is_none(), "{file}: a block does not end");
    found
}

/// The exit code and what was printed.
fn rulebound(args: &[&str], stdin: &str) -> (Option<i32>, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_rulebound"))
        .args(args)
        .current_dir(ROOT)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("the binary starts");
    let mut input = child.stdin.take().expect("a pipe");
    input
        .write_all(stdin.as_bytes())
        .expect("the program is read");
    drop(input);
    let done = child.wait_with_output().expect("the binary ends");
    let printed = String::from_utf8(done.stdout).expect("text");
    (done.status.code(), printed)
}

/// Runs a block and says how many claims it checked.
fn holds(block: &Block) -> usize {
    let at = &block.at;
    let exits = |command: &str, code: i32| {
        let (got, printed) = rulebound(&[command, "-"], &block.text);
        assert_eq!(got, Some(code), "{at}: {command}\n{printed}");
    };
    let words: Vec<&str> = block.claim.split(' ').collect();
    match words[..] {
        ["rule", "proves"] => {
            exits("test", 0);
            exits("prove", 0);
        }
        ["rule", "fault"] => exits("test", 1),
        ["rule", "open"] => {
            exits("test", 0);
            exits("prove", 3);
        }
        ["rule", "from", file] => {
            assert!(read(file).contains(&block.text), "{at}: not in {file}");
        }
        ["text", "from", command, file] => {
            let (_, printed) = rulebound(&[command, file], "");
            assert!(printed.contains(&block.text), "{at}: not in\n{printed}");
        }
        ["" | "text"] => return commands(block),
        _ => panic!("{at}: unknown claim `{}`", block.claim),
    }
    1
}

/// Every command line that starts with the built binary has to pass.
fn commands(block: &Block) -> usize {
    let lines = block.text.lines().filter_map(|l| l.strip_prefix(BINARY));
    lines
        .map(|line| {
            // The part between single quotes is one argument.
            let args: Vec<&str> = line
                .split('\'')
                .enumerate()
                .flat_map(|(i, part)| match i % 2 {
                    0 => part.split_whitespace().collect(),
                    _ => vec![part],
                })
                .collect();
            let (code, printed) = rulebound(&args, "");
            assert_eq!(code, Some(0), "{}: {line}\n{printed}", block.at);
        })
        .count()
}

#[test]
fn the_readme_shows_what_the_tool_does() {
    let checked: usize = blocks("README.md").iter().map(holds).sum();
    assert!(checked >= 7, "only {checked} claims were found");
}

#[test]
fn the_guide_shows_what_the_tool_does() {
    let checked: usize = blocks("GUIDE.md").iter().map(holds).sum();
    assert!(checked >= 6, "only {checked} claims were found");
}
