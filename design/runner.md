# Runner CLI decisions

Local reference runner. The behavior below is implemented by the crate at the project root. `rulebound` stands for the built binary, `target/release/rulebound`.

## Usage

```
rulebound check FILE
rulebound run FILE [ARG ...]
rulebound test FILE [--bound 500]
rulebound prove FILE
rulebound emit FILE
```

`--bound` bounds the generated inputs of one function. `test` then searches every body under a row, and every body with a row no input took, a second time with up to the bound of further inputs, so a function can try more inputs than the bound. A third pass, also up to the bound, looks for rows of the functions a function calls. When the search of a function ran to its end, its line names the rows no input took, as in `1 of 8 rows not taken: line 28` or `3 of 4 rows not taken: lines 5, 6, 7`. The witness step of `prove` uses the first pass only, so `test` can find a counterexample that `prove` does not look for.

`FILE` may be `-` to read stdin. `.rule` is a local example suffix, not a requirement. Each `ARG` is one separate closed draft expression, passed to `main` in order.

## Commands and evidence scope

| Command | Does | Evidence per call |
|---|---|---|
| check | Types and examples only, including zero examples. Runs no generated cases | Checked on this call |
| run | Evaluates `main` | Checked on this call, nested calls included |
| test | Examples plus bounded generated cases | Checked on these cases, not proofs. No valid inputs is unresolved |
| prove | Proof report, then input feasibility | Proved, Counterexample or Unresolved |
| emit | Writes the same generated verifier source that prove uses to stdout | None |

`prove` reports the two parts separately and uses bounded witnesses for feasibility. The proof report tracks each obligation and withholds every proof unless the entire backend succeeds, witnesses are admitted for every function and no counterexample is reproduced. All 7 gallery programs verify, graph through the private reviewed companion `proofs/reachability.dfy`. The original graph is unchanged and the companion adds no assumptions. The proof covers every finite valid graph for this algorithm, whatever literals the examples use. Reproduce with `rulebound prove examples/graph.rule`. The files under `proofs/` are built into the binary, so a changed one takes effect with the next build. A new file must also be listed in `COMPANIONS` in `src/verifier.rs`, and a test fails if it is not. `prove` and `emit` share one generated source, so what `emit` prints is what the backend verifies. Evidence never carries over between calls.

## Output

Plain text and replay evidence go to stdout. Runtime diagnostics go to stderr. Every command accepts `--json`, which prints one object:

```
{"command":"prove","status":"unresolved","evidence":[{"obligation":"ensures 1","kind":"unresolved","detail":"timeout"}]}
```

Allowed `status` values are `ok`, `fault` and `unresolved`. Allowed `kind` values are `checked`, `proved`, `counterexample` and `unresolved`. The owner approved this shape on 2026-12-20 as the surface the host port is compared on. A later change needs a new decision.

When a program is not proved, every obligation is unresolved. A line whose obligation the backend failed gives the cause, and for a failed guarantee the row. Every other line names the obligations that failed, at most three and the count of the rest, and claims nothing about its own. No line names the backend or its exit code. See [proof messages](../decisions/proof-messages.md).

Diagnostics on stderr name the failing clause, the actual operand values and the inputs of nested calls, all taken from recorded observations. A witness is bounded, so it is evidence only over the inputs tried.

## Known limits of generated inputs

- A bound that the generator reads off a `requires` or a refinement excludes values also when an earlier part of the contract would fault on them. With `requires a / b > 0` in front of `requires b > 0` no input has `b = 0`, so `test` passes where `run` faults. `prove` reports such a fault as an open obligation.
- The second and third pass change one place of an input at a time and take the first candidates of each place first. A row that needs two places changed, or a number late in the list of candidates, can stay out of reach at the default bound. A larger bound reaches further.
- The second pass checks a nested body against the contract of its own function. A wrong result that only a caller's contract catches is found only by the caller's own inputs. The third pass leads them on one change at a time, so a fault that needs several changes with no new row in between can still be missed. Stating the property on the function that holds the body closes it.
- See [generated inputs](../decisions/generated-inputs.md).

## Exit codes

| Code | Meaning |
|---|---|
| 0 | Success |
| 1 | Demonstrated fault |
| 2 | Usage error |
| 3 | Unresolved or limit reached, also an answer of more than 10,000,000 bytes |
| 130 | Interrupted |

## Environment

One Rust crate with no dependency, built with `cargo build --release`. The proof backend is Dafny. `prove` picks it in this order: the `BACKEND` environment variable, a local copy under `.tmp/spikes`, then `dafny` on the search path. The executable found by each lookup is trusted. If none is found, it exits 3 with a diagnostic. `prove` asks the backend for its version, and prints a warning on stderr when it is not the tested one, 4.11.0, or not named. The warning changes no evidence, no exit code and nothing in `--json`.

## Safety and recovery

- Commands never modify or delete input files. `emit` writes only to stdout.
- Every backend subprocess has a timeout. On expiry it is killed and the result is unresolved (exit 3).
- Interrupt prints no partial output. The tool ends by the signal, which a shell reports as 130. A backend started by `prove` stops with it when the interrupt reaches the whole foreground group, as from a terminal. When only the tool is signalled, the backend runs on until its own time limit and its private directory stays. The first implementation stopped the backend and removed the directory itself. The owner decided on 2026-12-20 to leave this as it is, see the [host language record](../decisions/host-language.md).
- Nothing is cached, so a rerun is always safe.
- No prompts. Behavior depends only on arguments, stdin and environment.
- `--help` and `--version` work on the root and on each command.

## Examples

```
rulebound check 'sort.rule'
rulebound run 'sort.rule' '[3, 1, 2]'
rulebound test 'sort.rule' --bound '500'
rulebound prove 'transfer.rule' --json
rulebound emit '-' < 'sort.rule'
```
