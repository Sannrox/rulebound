# Principles

These gates apply to every milestone and every change. Commands run at the project root against the built binary, `target/release/rulebound`.

## Durable quality gates

1. **Guarantees preserved.** Every guarantee checked or proved in an earlier milestone still holds after the change.
2. **Examples pass.** Every example FILE passes under `target/release/rulebound check FILE` and the suite passes under `cargo test`.
3. **Mutations rejected.** Each guarantee has a deliberately wrong variant. A failed proof alone does not show the variant is detected, since a weak backend also fails. Where the variant can run, a real counterexample must reject it. Otherwise it stays unproved and the record says why.
4. **Measurable gains.** A change shows improvement on real programs, such as fewer rows, fewer repeated expressions, more admitted calls or more proved obligations. Numbers come from the [benchmark guide](benchmarks/README.md).
5. **Every concept justified.** A new concept names the burden it removes, who pays for it and why existing concepts do not cover it. The reasoning is recorded in the [decision index](decisions/README.md).
6. **Unresolved stays unresolved.** A missing backend or a timeout is reported as unresolved. It is never counted as a proof and never counted as a failure.

## Working rules

- Checkboxes live only in milestone plans. Other documents point to them.
- A milestone is done when its exit evidence is recorded, not when its code is written.
- Later milestones stay provisional until the milestone before them closes.
