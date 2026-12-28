# Host language (H1)

Decided by the owner on 2026-12-20. The work item is H1 in the [0.3 plan](../roadmap/0.3-expressiveness.md). The port record at the end of this file says what was built and where it differs.

## Choice

The compiler moves from Python to Rust after 0.2 closes and before any 0.3 build task. The port changes no language behavior. The Python version stays as the oracle until the port reproduces its results, then it is deleted.

## Why

Python was never chosen. The first disposable spike was Python and [the implementation note](../design/implementation.md) generalized it.

- **The compiler cannot check itself.** The syntax tree is one node type with a string kind, and types are strings. On 2026-12-20 the package held about 117 string dispatch sites across the checker, runtime, generator and verifier, with no static checker configured. A new form that misses one site fails silently, and in the proof translation that is a soundness risk.
- **Host limits leak into meaning.** The runner raises the host recursion limit and reports a host recursion error as an execution limit. The host integer to text limit needs a guard in tests.
- **Later milestones need it.** 0.8 asks for speed and 0.9 for an installable tool and editor diagnostics. Both want one fast binary.

## Why after 0.2

- A port must be behavior identical, so no syntax or semantics decision may be open while it runs. L1 was open when this was decided and has since been deferred to after the port.
- X1 is the first independent evidence for the design. Reshaping the language is cheaper before the port.
- The rest of 0.2 adds little host code. Proof companions and programs carry over unchanged.
- 0.3 adds arithmetic, collection operations and pattern matching. Each touches the parser, checker, runtime and verifier, which is where a typed tree pays most.

## Start conditions

1. No syntax or semantics decision is open.
2. The JSON output shape in the [runner notes](../design/runner.md) is approved, since it is the surface the port is compared on. The owner approved it on 2026-12-20.
3. A fresh full benchmark run is recorded as the target.
4. R1 is done, so the 0.3 scope is known.

## Options cut

| Option | Why cut |
|---|---|
| Stay on Python and add a static checker with a tagged tree | Removes the silent missed case. Leaves speed, distribution and host limits, and the tree would be rewritten twice. |
| Port now | L1 is open and X1 has not run. |
| Port at 0.8 | 0.3 and 0.4 would be built on the untyped tree first and ported later. |
| Keep both implementations | Every language change would land twice. |
| Port and redesign together | Differences could not be told from regressions. |

## Fixed by the specification

`Int` is a mathematical integer and overflow cannot silently change an answer. The port needs arbitrary precision integers. How it gets them is chosen in H1.

## Complexity ledger

| Item | Payer | Kind | Decision |
|---|---|---|---|
| Two implementations during the port | Every change | Accidental | Keep for the port only. The language is frozen meanwhile and Python is deleted at acceptance. |
| Build step and toolchain | Every session | Essential | Keep. One crate and one binary. |
| Arbitrary precision integers | The port | Essential | Keep, per the specification. |
| Tests that import Python internals, 68 of 85 | The port | Accidental | Move behavior assertions to the command line surface, so one test serves both hosts. Generator internals become unit tests in the port. |
| A workspace of several crates | Every build | Accidental | Cut. |
| Tree redesign beyond typed variants | The port | Uncertain | Cut from H1. |
| Explicit depth and step limits | The runtime | Essential | Keep. No behavior may depend on the host stack. |

## Acceptance

The port reproduces the recorded benchmark table exactly. That means the same status for `check`, `test` and `prove` on every fixed and unfamiliar program, the same admitted counts, the same proved set, the same diagnostics and the same exit codes. Every wrong variant is still rejected. Rollback before acceptance is to keep using the Python version.

## Port record (2026-12-20)

The port is one crate at the project root with no dependency and no unsafe code. Integers of any size are implemented in the crate, since the language needs only addition, subtraction, comparison and text. The companion lint is written by hand, because a common pattern library classes some characters differently from the first host and the lint is a trust boundary.

### Evidence

- 791 recorded cases of the first host replay with identical standard output, standard error and exit code. They cover every command in both output forms on all 27 programs, every example call as a `run`, 295 cases that restate the first host's unit tests through the command line, and 102 cases just below and at the old nesting limits.
- The Python tool, its tests and the recorder were deleted on 2026-12-20, after a last run passed its 87 tests and matched every recorded case.
- The benchmark table from the new binary equals the first host's table on all 27 programs, 81 rows. 19 programs prove, 8 are unresolved, 26165 calls are admitted and 232 examples pass.
- An independent review compared the two hosts on about 21000 further command runs and on 1200000 generated companions. It found no companion the new lint accepts and the first host rejects, and no proved result the first host does not give, apart from the differences listed here.

### Differences from the first host

None of these is reached by a recorded case.

| Area | First host | Port |
|---|---|---|
| Record or sum types nested 2492 deep or more, in `emit` and `prove` | Reports a resource limit, exit 3 | Translates and proves |
| Generated inputs for types within a few levels of the old depth limit, such as a refinement chain of 4984, a sum nested 2492 deep or a list type nested 4985 deep | Reports an execution limit | Reports checked |
| Interrupt | Exits 130, stops the backend and removes its private directory | Ends by the signal. When only the tool is signalled, the backend keeps running and the directory stays |
| A text file without an interpreter line named as the backend | Cannot be started, unresolved | The system shell runs it |
| A backend file whose execute permission does not apply to the user | Skipped during lookup | Found, then fails to start |
| Output to a closed pipe | Exits 120 with an error | Exits 0 silently |
| Help and usage wording | First host's wording | Different wording, same exit codes |
| A `--bound` beyond the machine word | Exact | Saturates |
| A nest at the old depth limit that ends in a syntax error or at a line that closes the item | Reports a resource limit, exit 3 | Reports the syntax fault, exit 1 |
| A value nested 2496 deep or more shown inside a diagnostic | Reports a resource limit, exit 3 | Prints the diagnostic with the value, exit 1 |
| The witness step of `prove` for a function with exactly 4989 parameters | Checked | Reports a resource limit |

The port keeps the old depth limits elsewhere through calibrated constants, so that recorded behavior stays the same. Replacing them with one limit stated in the crate's own terms is a later simplification and changes behavior only at extreme depth.

### Decided by the owner on 2026-12-20

- **Lint gaps in both hosts.** The review found that the lint accepted a lemma without a body when a brace followed from another declaration or expression, for example a `type` declaration after it. Neither host reported a proof, only because the backend treats its own warning as fatal. The owner adopted the suggested rule: reject `type`, `datatype`, `newtype` and `const` declarations and a body brace that follows `in`, an operator or a collection display. It is built. The four words are banned anywhere in a companion. The body of a declaration is its first brace, and that brace must stand where an expression has ended, so not after an operator, a clause keyword or a word that waits for an operand. One shape the suggestion did not name is closed with it, since it is the same gap: a `match` with braces in a header, which the backend accepts and which also ends in a brace. A header may hold no `match`. The four reviewed companions pass unchanged and all 791 recorded cases still replay. A fresh reviewer session then tried to get an unproved fact past the lint, with generated and hand written companions checked against the backend, and found no way. The rule rejects three honest shapes: a collection display or a `match` in a header, which move into the body or a predicate, and a function whose result type ends in `>`, which names its result as generated functions do.
- **Interrupt handling.** Stays as it is. The tool ends by the signal, and no dependency or unsafe code is added for it. The [runner notes](../design/runner.md) describe the behavior.

### Decided by the owner on 2026-12-27

- **Where companions live.** In the binary. Before, their directory was fixed when the crate was built, so the binary could not be moved. See [decisions](README.md).
