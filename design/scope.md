# Why draft 0.1 stops at pure decisions

The reviewer should be able to predict permitted outcomes and identify what a host must enforce. The author should be able to write one function and reuse its guarantees across verification and runtime checks. A small syntax is useful only if it reduces the total work for both.

## Reuse decision

- **Job.** Describe typed inputs, executable decisions, evidence and external obligations in a reviewable source proposal. Preserve deterministic evaluation, identity, ordering, recovery assumptions and uncertainty. No durable state, protocol or permission changes.
- **Verdict.** Generalize the existing case notation with typed signatures and the proven separation of clauses from executable rows. Reuse the reading tests and independent examples. Reuse the earlier interpreter for the overlapping subset. Its missing type checker precludes treating this as executable language support.
- **Edge.** The draft includes pure typed entry points, records, sums, refinements, recursive lists, helper predicates and examples. Host admission, transactional writes and remote effects remain outside. A temporary comparison of the paper examples with existing checks may normalize the syntax. No runtime, package or deployment added.
- **Search.** Checked the draft history, examples and spike for grammar, entry point, syntax, module, capability, effect, queue, registry and adapter. Searched neighboring projects for exhaustive guards, contract languages, refinement checkers and executable contracts. The project still has no repository history, worker or adapter layer. The original proposal covers effects in principle. The earlier stale-write experiment shows why a decision alone cannot guarantee atomicity.

## Prior art

The [earlier survey](prior-art.md) and [shared contracts experiment](shared-contracts.md) cover proofs and conditional checks. Additional code, issue and package searches covered match guards, unmatched patterns, preconditions and postconditions.

| Candidate | Take | Edge case and adaptation |
|---|---|---|
| Grammar and nested match resolution, revision fcb2042d, MIT | Pattern | Keep clause order and pattern bindings through resolution. Require one matching row, including when a wildcard is present. Reject repeated bindings. |
| Unique-hit evaluator, revision 23d2f08e, Apache 2.0 | Pattern | Preserve all matching rows for diagnostics. A missing result is an error. No default-output path. |

No code was copied. The key distinction is between a choice left open by a guarantee and ambiguity in a body. The former lets authors change algorithms. The latter makes the current program impossible to interpret deterministically.

## Complexity decisions

| Priority | Burden, evidence and payer | Decision and cost moved |
|---|---|---|
| 1 | Essential. Reviewers need a durable promise independent of an algorithm. Two different graph orders passed verification. | Keep one body and one set of guarantees. The author must name any important ordering property. |
| 2 | Accidental for a language experiment. A runtime claiming atomicity would require real isolation and recovery. The stale transfer created 80 extra cents. | Defer storage and remote execution. Remove two integrations from this draft. Host implementers still own both. |
| 3 | Uncertain. A general quantifier language adds syntax and runtime cost. Checking all vertex subsets already has a limit. | Use ordinary helpers here. The graph program pays for two extra recursive functions and potentially exponential checks. Review that tradeoff before standardizing it. |
| 4 | Accidental. Parallel bodies, proof annotations and alternate runtime definitions grow maintenance work. | Keep one case body, infer progress and check suggestions. Compiler maintainers own inference. Unresolved proofs remain visible. |
| 5 | Uncertain. Capability syntax, mutable parameters and concurrency create commitments before an effect runtime exists. | Defer all three. No migration from a published language is required. The draft cannot implement a service by itself. |
| 6 | Accidental. `unique` is used by one program and can be expressed as two recursive `when` rows. Keeping it as a built-in adds surface area to the spec without covering a second program. | Drop from built-in collection operations. Define it in the graph program. Authors who need it elsewhere write the same two rows. |

## Next reading test

At the December 26 design review, the design author can give readers the public signatures, guarantees and any helper predicates referenced by those guarantees. Hide implementation rows. Ask whether a different duplicate index is allowed, whether a successful transfer can move the wrong amount and whether a worker can send twice. Then reveal the rows and record which answers change.

Expected answers are yes, yes and yes when considering only the three contracts. The transfer body fixes the amount, the search happens to choose the first match and the payment service must enforce deduplication. No human timing results exist yet. If readers need the body to understand a stated promise, revise the contract before adding syntax.

Can a reviewer understand the graph guarantee without having to verify a second traversal algorithm?
