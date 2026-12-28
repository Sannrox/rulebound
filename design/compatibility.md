# Draft of the 1.0 promise

**Not in force. The owner decides whether and when to give it, since it cannot be taken back.** Until then every rule here may change.

## What would stay

A program that `check` accepts under 1.0 keeps its meaning under every later 1.x.

| Subject | Promise |
|---|---|
| Programs | An accepted program stays accepted, with the same names and types. A new form may come in 1.x if no accepted program changes. It may use `use`, `let`, `otherwise` and `import`, which are reserved for that. Other new reserved words and built-in names wait for 2.0, since they could clash with a name in use. |
| `run` | The same arguments give the same answer, printed the same way. |
| `check` | A program that passes keeps passing. A program that is rejected may be accepted later, when a new form gives it a meaning. |
| `test` | A fault found in a program of the suite is still found at the default bound. For other programs the search may change, and a fault found once may need a larger bound. The default bound may change. |
| `prove` | A proved program of the suite stays proved with the tested backend. Another program may become unresolved when the translation changes, but never proved with a failing input. An unresolved one may be settled. |
| Exit codes and `--json` | The codes, the fields and the values of `status` and `kind` stay. |
| Limits | A program within the step and depth limits stays within them. Limits may rise. |

## What may change

- The wording of messages and evidence, and the counts in them.
- The source that `emit` prints.
- The time and memory a command takes.
- The rule that attaches companions, until the owner decides it.

## The one exception

Where the tool departs from the specification, the specification holds. That covers a proof of a program with a failing input, a wrong answer of `run` and a program `check` should have rejected. The next version fixes it, and its notes name the programs of the suite it affects.

## How it is checked

The replay test holds the 27 programs, their copies and the study programs with `check`, `run`, `test`, `prove` and `emit`, each `run` with at least one input. The wrong versions of the study have `test` only. A run that records cases again refuses a changed exit code, a changed answer of `run` and any loss in the number of proofs or counterexamples, see `keeps_promise` in `tests/golden.rs`. `test` and `prove` may find a new fault. It does not compare what a proof or counterexample says, nor the fields of `--json`, so rewritten cases still have to be read.

## What the specification needs first

The [specification](specification.md) is still a draft. Its rules match the tool, but these sentences do not fit a frozen text:

- The title says "Draft 0.1", and the second paragraph calls it a proposal without a release.
- Section 3 calls mutual recursion deferred. The tool rejects it. A frozen text says that.
- Section 6 speaks of version 0.1.
- The last paragraph of section 7 describes an earlier prototype, a search sentinel and a graph check limited to ten vertices.
- The last paragraph of section 8 asks what the next review should decide.
- The step and depth limits are named in no place a user would look.
