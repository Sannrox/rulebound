# Verification and usability

## Reuse decision
- **Job:** Close unproved preconditions and make failures readable without growing the language. Extend the current verifier with reusable checked proof hints, and extend existing diagnostics.
- **Verdict:** Generalize
- **Concept:** The existing verifier translation, evidence kinds (proved, checked, counterexample, unresolved), source spans, runtime observations, replay and CLI. A hint is a named lemma in a local proof companion. It is attached to a function by name, so there is no new syntax and no new public contract.
- **Edge:** Domain proofs live in the companion, never in the compiler. The compiler only emits code, resolves hint names and reports evidence. The companion allows no axioms, no assumptions and no unsafe imports. The exact emitted code must appear unchanged in the verified source. Diagnostics read recorded observations and never re-evaluate.
- **Searched:** Local project and local proof spike, plus a peer search of public tutorials and the standard library. Terms: `lemma`, `ClosedLemma`, `DisproofLemma`, `get_source_segment`, `*.dfy`, `proof`, `diagnostic`. The peer search found the tutorial pattern and the slicing idea in the prior art table and no reusable code.

## Prior art take

| Source | License | Take | Decision |
|---|---|---|---|
| Online tutorial on lemmas and induction | Not relied on | Pattern only: sequence path suffix induction plus a closed subgraph lemma | Reimplement as companion lemmas, copy nothing |
| Standard library `ast.py` `get_source_segment` | Permissive (PSF) | Idea of slicing source by span | Byte columns are wrong here, so use character offsets. Copy no code |
| Earlier proof decisions | Local | An unproved fact is never assumed | Kept as a hard rule |

## Scope
- Hint resolution by function name, checked by the verifier on every `prove` call.
- Companion lint that rejects axioms, assumptions, imports outside the companion, type and constant declarations, and a declaration whose only brace belongs to a header expression.
- Verbatim check that emitted code is present in the verified source.
- Diagnostics that reuse spans, runtime observations, replay and CLI output.
- Ten independent new stress programs.

## Complexity ledger

| Item | Cost | Decision |
|---|---|---|
| Hint syntax in the language | Grammar and checker change | Cut. Hints bind by function name in the companion |
| Axioms for domain facts | Unsound if wrong | Cut. Unproved stays unresolved |
| Proof logic in the compiler | Couples domain to compiler | Cut. Lives in the companion |
| Hint cache across calls | Stale proofs | Cut. Evidence never carries over |
| Re-evaluation for diagnostics | Second evaluator path | Cut. Render from recorded observations |
| Companion file | One more artifact | Kept. Smallest place for domain proofs |

## Decisions
- Companion lint failure is a diagnostic and withholds all proofs.
- Missing verifier or timeout is unresolved, exit 3, never a fault.
- A reproduced counterexample is a fault, exit 1, with the recorded observation shown at its span.
- Spans use character offsets so non-ASCII source reports correct columns.
- JSON output gains no new `kind` values. Hint use appears in `detail`.

## Graph reachability proof

All 7 gallery programs now verify. The graph program verifies through the private reviewed companion `proofs/reachability.dfy`. The original graph program is unchanged and the companion adds no assumptions.

Reproduce with `target/release/rulebound prove examples/graph.rule`. Any lint failure or unproved obligation withholds all proofs.

The argument has four parts.

- Path shortening. Any path from start to goal can be cut to one with no repeated node, so it has at most N nodes, where N is the node count.
- Closure. The final seen set contains start and is neighbor closed, so every vertex reachable from start lies inside it. A goal outside seen is unreachable.
- Visited invariant. Every visited node is reachable from start, because the visited set grows only by neighbors of visited nodes.
- Progress. Each step either lowers the unseen count or keeps it and shortens the queue, so the lexicographic measure decreases and the search ends.

Scope covers every finite valid graph for this algorithm, whatever literals the examples use. Trust rests on the backend executable found by lookup, the translator, the companion lint and the verbatim check that emitted code appears unchanged in the verified source.

Domain facts live in the companion, not in the compiler, and the companion cannot alter emitted code. The trusted computing base includes the translator that emits the code. `prove` and `emit` share the same generated source.

A graph variant whose mutation drops all neighbors is rejected and never reported as proved.

## Check and test

`check` covers types and examples only and runs no generated cases. `test` adds bounded generated cases. Both are evidence over the inputs tried and neither is a proof.

## Diagnostics

A failure report names the failing clause, the actual operand values and the inputs of nested calls. All of it is rendered from recorded observations. Runtime diagnostics go to stderr and replay evidence goes to stdout. Witnesses are bounded, so a witness is evidence only over the inputs tried.

