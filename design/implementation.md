This note describes the first implementation in Python. The crate at the project root replaced it in task H1 of the [0.3 plan](../roadmap/0.3-expressiveness.md).

# Implementation decision note

## Reuse decision
- Decision: Generalize the disposable case interpreter and compiler spike into one Python 3.11+ package named rulebound. Copy no experiment-specific logic. Keep only the shape of translating once, running checks and replaying failures.
- Inventory: the local project and peer worktrees were searched for executable contracts, a type checker and a Pratt parser. No real parser, services, queue, git history or adapters exist beyond the spike.
- New: parser, typed AST, checker, runtime, bounded search and replay, CLI, tests.
- Optional: an adapter to the existing local 4.11 verifier. It is off by default and the core has no dependency on it.

## Prior art
Each take comes from reading the candidate implementation.
- indenter.py 68c8727e (MIT): take the pattern for indent alignment, blank lines and comments (issue 863). Reimplement it against the draft's column-one and continuation rules.
- compiler.c 795e23c8 (MIT): take the prefix and infix precedence pattern for the Pratt table. Comparison stays non-associative.
- fcb2042d (MIT): take the pattern of calling an external verifier on isolated temp sources. Never run it inside the source directory.
- Earlier proof and automation decisions: an unproved fact is never assumed.

## Scope
Parser, checker, runtime with contract checks, bounded generated cases with replay, CLI and tests. The spec and all six real programs stay unchanged and serve as the acceptance corpus.

## Triggers
A CLI run on a source file, closed examples, or bounded search over valid inputs.

## Quality goals
- One typed representation feeds the checker, runtime and verifier translation.
- Source spans on every clause, call and row.
- Evidence kinds (proved, checked, counterexample, unresolved) are reported separately.
- Tests are focused and use in-memory stores and temp paths with process id plus a unique suffix, so parallel agents do not collide.

## Failure edges
- Verifier missing or timed out: unresolved, never failed.
- Search bound reached: report no semantic answer.
- Gap or overlap on a valid input: definition error.
- Malformed program or failed required check: diagnostic, result withheld.
- A crash mid-run leaves no durable state, and temp sources are removed on exit.

## Complexity tradeoffs
- No effects, mutual recursion or atomic keyword.
- Enumeration over a solver by default, with a stated size bound and no performance promise.
- Tagged search results replace the spike's integer sentinel.
- Type checking and execution share the AST, which costs some upfront typing work and avoids a second translator.
