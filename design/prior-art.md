# What should a contract reviewer see?

**Show a permitted outcome that violates a property the reviewer cares about.** When no property is available, show two different outcomes as a question. Calling every difference a bug would reject a fair race. Looking only at return values would miss a duplicate charge.

The design thesis is that a reviewer can identify the missing guarantee, explain its consequence and preserve legitimate choices without reading the body. Whether this saves time is still open.

## Three checks

I used finite enumeration and a local constraint solver on hand-written models. These checks cover the models below. They do not verify a program, establish author intent or measure reviewer performance.

### [Withdrawal](../examples/withdraw.md) · An unexplained difference

For account 42 with 100 cents, withdrawing 30 permits both (42, 70) and (99, 70). Ask **“May a withdrawal change the account ID?”** The example with ID 1 cannot answer for ID 42.

I enumerated two IDs {42, 99}, balances 0 through 100 and amounts 1 through 130. Of 26,260 inputs, 10,100 had two allowed successes and 16,160 had only the error. Preserving identity left exactly one result per input. The counts describe the general clauses without treating the proposal's two examples as universal rules.

The independent integer query used nonnegative IDs and balances, positive amount and two successful outputs with nonnegative balances equal to the initial balance minus amount. Asking whether the outputs can differ was satisfiable. Adding identity preservation to both made it unsatisfiable. This says nothing about a uniquely specified but incorrect fee.

### [Transfer](../examples/transfer.md) · A legitimate difference

Start at (A, B, C) = (100, 0, 0). Each recipient requests 80. Enumerate every ordering of two reads and two commits where each read precedes its own commit. Each successful commit atomically writes the saved source balance minus 80 and credits its own recipient. A read below 80 leads to no change.

| Final balances | Schedules | Judgment |
|---|---:|---|
| (20, 80, 0) | 1 | B wins |
| (20, 0, 80) | 1 | C wins |
| (20, 80, 80) | 4 | Both read 100 before either commits |

The shortest explanation is the change in total from 100 to 180. The schedule counts are not probabilities. Requiring exactly one success rules out the third row for this scenario. Conservation alone would also allow doing nothing, so check that one request succeeds. This model excludes other writers and failures.

### [Payment](../examples/process_payment.md) · An invisible difference

| History | Local receipts | External charges |
|---|---:|---:|
| Accepted, crash, retry returns prior charge, save | 1 | 1 |
| Accepted, crash, retry charges again, save | 1 | 2 |

I modeled completed retries with receipt count fixed at one and charge count in {1, 2}. Comparing receipt counts cannot distinguish the histories. Comparing charge counts can. Constraining the count to one removes the difference by assumption. A real review must establish the external service's guarantee, including key lifetime. The model omits unresolved payments and proves nothing about eventual recovery.

## What to borrow

| Technique | Decision for this design |
|---|---|
| Preconditions, postconditions and limits on writes | Keep the three questions separate. A limit on writes to existing memory cannot by itself preserve the ID of a newly returned value. |
| Refinements | State nonnegative cents once. Keep relations between old and new values at the operation. |
| Effect types and reference capabilities | Distinguish what an operation can do, who can access state and which state changes are allowed. Exclusive access alone cannot prevent a repeated request. |
| Independently checkable proofs | Keep the input, assumptions, result and violated property together so a reader can replay a finding. Distinguish an inconclusive search from an impossible outcome. |
| Specification strength and mutation | Check that valid inputs and allowed results exist before testing uniqueness. Try deleting one clause and see whether the examples still pass. |
| Invariants inferred from executions | Offer observed regularities as questions. A trace where B always wins is poor evidence that B must win. |

## Reuse decision

- **Job.** During review, turn stated constraints into reproducible examples of what they allow. Preserve ordering, retry assumptions and uncertainty. Local read-only checks need no credentials, persistent service or background work.
- **Verdict.** Reuse the reading test in the [project guide](../README.md). The scenarios supply inputs and the [critique](critique.md) already proposes comparing outcomes. Keep domain judgments in the examples.
- **Search.** Checked all project files for review, guarantee, witness, counterexample, replay, solver, extension, adapter, plugin, registry, queue and worker. The reading test fits fully. The proposal's simulation idea covers histories in principle but has no implementation. There is no repository history, dependency manifest, adapter or worker here.

## Evidence and implementation choices

Local project and worktree search covered underspecification, weak contracts, specification mutation, contract mutation, counterexample generation and model evaluation. No reusable implementation surfaced. The project has no shared library dependencies. External searches covered code hosts, package indexes, papers and issue trackers for weak postconditions, differing outputs, specification tests, symbolic comparison, inferred invariants, blocked effects and unknown solver results.

| Candidate and source locator | Take | Useful behavior and limits | License |
|---|---|---|---|
| Strength certificates, preprint 2611.15548 | Pattern | Separate a uniqueness argument from a concrete pair of verified implementations. Our hand-written outcomes establish permission in a relation only. | Paper only, no code reused |
| Specification mutation, revision 28d01ef6, MutationEvaluator.cs and binary search postcondition tests | Pattern | Check vacuity separately. Duplicate search keys can admit multiple correct indices. Show the changed clause because operator names can be ambiguous (issue 1). A full mutation pipeline needs a verifier. | No project-wide license found |
| Symbolic behavior comparison, revision 1b2f31fc, diff_behavior.py and its tests | Pattern | Compare post-call arguments as well as returns. Tests cover nested mutation, exceptions and unreproducible differences. Blocked effects can masquerade as program errors (issue 388). Requires two callable bodies. | MIT by default, bundled exceptions |
| Integer constraint solver, local binding 5.1.0, check and model methods | Depend for the experiment only | Query the relation directly. Inspect a model only after a satisfiable result. Unknown stays inconclusive (issue 4671). The translation still needs independent review. | MIT |

## Smallest next experiment

The biggest recurring cost is asking authors to restate every guarantee. Test whether a concrete example helps a reviewer supply the missing one.

| Priority | Cost and evidence | Decision and tradeoff |
|---|---|---|
| 1 | Reviewers must decide which differences matter. All three cases require judgment. Essential. | Keep one question per example. A human still decides intent. High confidence. |
| 2 | Authors might have to learn a second notation and maintain duplicate properties. Uncertain. | Compare plain clauses with the same clauses plus one witness. Three examples to prepare, no syntax commitment. Risk of leading the reader. |
| 3 | Tool builders would maintain a parser, interpreter and backend before measuring value. Accidental for this test. | Defer all three. No migration. Manual translation costs one model per case and can drift. High confidence for these small cases only. |
| 4 | Operators would need a scheduler and fault model for replay. Uncertain at this stage. | Use the six schedules and two explicit histories now. Revisit simulation when a real failure escapes those bounds. Manual coverage misses longer histories. |

**Decision on 2026-12-26.** The design author prepares blind copies without the headings that reveal the answers. Give independent readers either plain clauses or clauses with a concrete outcome. Record time, missed hazards and legitimate outcomes rejected. Advance to an automated experiment only if witnesses reduce misses without rejecting either valid winner or increasing median review time. With insufficient observations, leave the question open. The exercise is reversible and needs no change to the original examples.

Can a reader notice the second charge without the author first having to specify that charge count matters?
