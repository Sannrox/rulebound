# Decisions

This index links the existing design sources. A decision lives in the design document nearest to it and gets one row here.

| Topic | Source |
|---|---|
| Language grammar | [specification](../design/specification.md) |
| Scope and why effects stay out | [scope](../design/scope.md) |
| Runner commands, exit codes, output shape (JSON shape approved 2026-12-20) | [runner](../design/runner.md) |
| Proof hints, companion, diagnostics | [verification-usability](../design/verification-usability.md) |
| Stress evidence and 0.2 scope | [stress](../design/stress.md) |
| Prior art | [prior-art](../design/prior-art.md) |
| Origin of the design | [proposal](../design/proposal.md) and [critique](../design/critique.md) |
| Checked induction companions for P1 (planned) | [checked-induction](checked-induction.md) |
| Local bindings (decided 2026-12-20: no new form in 0.3, one rule against shadowing) | [local-bindings](local-bindings.md) |
| Host language, port after 0.2 (decided 2026-12-20). Also the stricter companion lint and interrupt handling (decided 2026-12-20) | [host-language](host-language.md) |
| Collection operations for C1 (decided 2026-12-20: `all` and `any`, ranges after `in`, two-sided slices. No `sum` or `count`. Built in C2) | [collection-operations](collection-operations.md) |
| Pattern matching for M1 (decided 2026-12-20: a body as the result of a row, the test `is`. No guarded rows, `otherwise`, or-patterns or literal patterns. Built in M2) | [pattern-matching](pattern-matching.md) |
| Arithmetic for A1 (decided 2026-12-20: `*`, `/` and `%` with a positive divisor, `min` and `max`. No negative divisors. Built in A2) | [arithmetic](arithmetic.md) |
| Scope after 0.3 for D1 (decided by the agent 2026-12-21: verification next, modules one milestone later) | [0.4-scope](0.4-scope.md) |
| A verdict per obligation for O1 (option A decided by the agent 2026-12-21, options B and C decided against by the owner 2026-12-28) | [obligation-verdicts](obligation-verdicts.md) |
| Proof help for V1, I1 and T1 (decided by the agent 2026-12-21: a measure through a call and an induction for a stated fact are built, no recognizer for recursive tests, no new syntax) | [proof-help](proof-help.md) |
| Proof messages for G1 (decided by the agent 2026-12-21: five reasons on unresolved lines reworded, the wider check for range tests) | [proof-messages](proof-messages.md) |
| Generated inputs that reach every row for R1 (decided by the agent 2026-12-21: a second pass per body under a row, a report of rows not taken) | [generated-inputs](generated-inputs.md) |
| List growth and the step budget for B1 (decided by the agent 2026-12-21: one step per 16 list elements built or read) | [list-budget](list-budget.md) |
| Rows 0.5 to 0.8 after the study for U2 (decided by the agent 2026-12-27: no new syntax in any of them) | [after-unseen](after-unseen.md) |
| Scope after 0.4 for D2 (decided by the agent 2026-12-26: a study of ten new programs before any build of 0.5 to 0.7) | [0.5-scope](0.5-scope.md) |

## Evidence

Numbers come from the commands in [benchmarks](../benchmarks/README.md). A decision cites the run that supports it, with the date.

## When to record next

Record a decision before building anything that touches a public contract, syntax, a stored or wire format, an exit code, the JSON shape or a trust rule. The owner decided the four records of 0.3 on 2026-12-20, each as recommended in its decision table. The JSON output shape in the runner notes was approved by the owner on 2026-12-20 as the surface the host port is compared on.

Each record states the choice, the evidence, the options cut and who decided. Routine reversible choices need no record.

## Decided by the agent

On 2026-12-21 the owner delegated owner decisions to the agent under one rule. The agent decides when the evidence clearly favours one option and the choice can be undone without breaking existing programs. When it is not confident it parks the item with a concrete draft and continues with what does not depend on it. It always asks before loosening a trust rule, before anything destructive and before anything published. The owner may overturn any row below.

| Date | Decision | Evidence | Confidence | How to reverse |
|---|---|---|---|---|
| 2026-12-21 | Companion attachment stays by name through 0.3. M2 writes no new companion. The comparison copy of `caret_pick` stays unresolved where `proofs/best.dfy` no longer applies. | A companion for the copy would name a subset of the functions of the original, so by today's rule it would also attach to the original and change a proof that must stay unchanged. Any other rule changes how hints are trusted, which the agent does not decide. The [sketches](sketches/matching/README.md) already show that a rewritten companion closes the copy. | High | Decide an attachment rule, then add the reviewed companion from the sketches. No program changes. |
| 2026-12-21 | The specification now says that a match row with a bare name binds its subject and that a function without parameters serves as a named constant. | Both forms work today. X1 asked for named constants in 3 programs and for a local name in 6, and its authors did not find either form. A hand probe that uses both checks, tests and proves. No behavior changes. | High | Delete the two sentences in sections 1 and 3 of the [specification](../design/specification.md). |
| 2026-12-21 | M2 lands with a measured loss and no change to the generator: `test` finds fewer mistakes inside a nested body than inside the helper it replaced. | The record named the risk and asked M2 to measure it. Of 80 planted gaps that need particular data, `test` finds 77 in the helpers and 27 in the nested bodies. A bound of 4000 recovers program 01 and not `caret_pick`, so a larger budget is no fix. `prove` names the nested body for all 80. No existing program changes, and mutations that break a guarantee are caught equally. Numbers are in the [benchmark guide](../benchmarks/README.md). | Medium | Nothing to undo. Directed generation or a report of rows that no generated input took can be added later without changing a program. It is listed as a candidate in the [0.3 plan](../roadmap/0.3-expressiveness.md). |
| 2026-12-21 | The milestone after 0.3 is verification. Modules, imports and generics move one milestone back. | With the 0.3 forms no function is identical in two of the 27 programs and one helper shape is shared, so the exit evidence of the modules row would be empty. 8 programs are unresolved with 11 open obligations, and the study ranks the missing lemma and measure as its largest remaining friction. See the [scope record](0.4-scope.md). | High | Swap the two rows of the [roadmap](../ROADMAP.md) back. No program and no code depends on the order. |
| 2026-12-21 | An unresolved proof line that names no cause will name the obligations that failed. No verdict, exit code or JSON kind changes. | Program 03 prints 114 unresolved lines and 3 name a problem. See the [record](obligation-verdicts.md), option A. Reporting an obligation as proved in a program that is not proved is left to the owner. | High | Restore the old text and record the changed cases again. |
| 2026-12-21 | In `prove`, a divisor that is not shown positive is blamed on the obligation and line a read out of range gets in the same place, and not always on the line of the function. | The arithmetic record put it on one line and also says the rule follows that of an index. The review showed the two disagree: `when xs[0] > 0` names the guard and `when xs[0] / b > 0` named line 1, and a function with several divisions got one line for all. No earlier case changes. | High | Restore the special case in `blame` and record three cases again. |
| 2026-12-21 | Five reasons on unresolved proof lines are reworded, and the check for range tests the backend cannot use looks at the whole term. The product name and exit code of the backend leave the output. | The study lists the old messages as unclear. The wider check flags no test the backend accepts and lets none through on 1928 tests, where today's lets 282 through. No verdict, exit code or JSON kind changes. About 100 recorded cases get a new reason, each checked by script. See the [record](proof-messages.md). | High | Restore the old text and rule and record the changed cases again. |
| 2026-12-21 | The translation gets no recognizer that turns a recursive test into `all` or `any`. | The rule closes 10 obligations of the originals and none of the copies in today's language: 13 of 16 copies prove once the author writes such a test with `all` or `any`, and no copy uses a companion. See the [proof help record](proof-help.md). | High | Build the rule from the survey's files. No program depends on its absence. |
| 2026-12-21 | The translation proposes the length of a list as a measure when a recursive call passes a shorter list through a function, and it gives a fact stated as a Boolean function with `ensures result` an induction. 0.4 adds no syntax for measures or facts. | Prototyped and measured on all 43 programs and copies: no proof is lost, the first closes the termination of `drain`, the second lets program 09 prove with a fact of four lines. Wrong variants of both stay unproved and are rejected by counterexamples. See the [proof help record](proof-help.md). | High for the measure, medium for the fact | Remove either rule from the translation and record its cases again. |
| 2026-12-21 | `test` searches every body under a row like a function of its own, with neighbours of inputs that took the row above, and reports rows no input took. Trying values that a later bound excludes is not built. | A prototype finds 66 of 80 planted gaps where today finds 27, and 60 of 64 on a second set. Counts change only for functions with a body under a row, which exist only in the copies, and for 5 functions with a row never taken. No admitted count falls. See the [record](generated-inputs.md). | High for the mechanism, medium for its constants | Remove the second pass and the suffix and record the changed cases again. |
| 2026-12-21 | Lists cost one further step for every 16 elements an operation builds or reads, so a list grown by doubling ends in the step budget and not in memory. Reads also count records, variants and lists inside records and variants, and so does the check against refinements. A plain field is free. | Before, 22 doublings built 4 million elements in 200 MB within the budget. At 16 every chain tried ends in the budget under 64 MB and 2 seconds, the worst at 41 MB; at 32 it reaches 79 MB. No recorded case changed. See the [record](list-budget.md). | High | Raise `LIST_GROUP` beyond any list, or remove the charges. No program changes except by finishing sooner. |
| 2026-12-26 | A value inside a message is cut off with `...` after 65,536 bytes and the verdict stays. `run` answers a text over 10,000,000 bytes with the existing resource limit, exit code 3. | A value of shared parts printed 1.9 GB from a program of a few dozen steps. No recorded case comes near either limit and none changed. See the [record](list-budget.md). | High | Raise or remove `SHOWN_LIMIT` and `ANSWER_LIMIT`. |
| 2026-12-26 | 0.5 opens with a study of ten unseen programs. No build of the rows 0.5 to 0.7 starts before it, and each needs the owner. | The trigger of the modules row is not met, and the corpus cannot show a need for shared definitions or effects, since every program is one file written to fit the language. `check` and `test` take 1.8 s over all 43 files, so performance has no measured need either. See the [record](0.5-scope.md). | High | Delete the study programs. No code depends on them. |
| 2026-12-27 | The default bound of `test`, and of the witnesses of `prove`, goes from 250 to 500 inputs per function. | `test` finds 9 of the 10 wrong versions of the [study](../design/unseen.md) where it found 6, and `prove` 7 where it found 5. 1000 finds no more. `test` over 53 programs takes 4.6 s instead of 2.7 s. Of 1698 recorded cases 242 change in counts only and 2 gain a counterexample in a program that was already rejected. No proof is lost. Numbers are in the [benchmark guide](../benchmarks/README.md). | High that it helps, medium for the number, since it was chosen on these ten | Set `DEFAULT_BOUND` back and record the changed cases again. `--bound 250` gives the old search. |
| 2026-12-27 | 0.5 closes without a build. Programs of one domain share a file through a `main` over a variant. No imports, packages or type parameters. | The row's trigger asks for copies that no existing form removes. The copies of the study are 23 of 743 lines, and both domains prove today in one file each. The known cost is that one mistake withholds every proof of its file. See the [record](after-unseen.md). | High that nothing is needed now, medium that it stays so | Build option B or C of the record. Both only add, so no program changes. |
| 2026-12-27 | 0.8 is deferred. No compiled execution. | The study programs prove in 1 to 3 seconds and test in half a second at most. A compiled form would be a second implementation of the meaning. See the [record](after-unseen.md). | High | Open the row when a needed program takes over a minute to prove. |
| 2026-12-27 | 0.6 adds no form for state. It is a page on the host's duties and a simulated host that runs study programs through races, crashes and retries. | Three study programs prove the retry, race and stale writer rules over a record passed in and returned. A store in the language would still have to be trusted. See the [record](after-unseen.md). | High that no syntax is needed for the exit evidence, medium that authors will not want one later | Delete the page and the test. A form can be added later without breaking a program. |
| 2026-12-27 | 0.7 is a rule for authors and no form: every effect the host must perform is returned by `main` in a type of its own. | A program cannot perform an effect, so no compiler check could find one the author left out. In a reading test both readers found 6 of 8 effects on the originals, 7 under a first form of the rule and 8 under the final one, and two more found all 6 effects of programs the rule was not tuned on. See the [plan](../roadmap/0.7-effects.md). | High that a mark would not find more, medium that authors keep the rule | Add a mark later. No program changes. |
| 2026-12-27 | 0.9 builds no package format and no language server. The crate installs from source, and editors read what `check` prints. | Programs share no files since 0.5, so a library package would be empty. Two editors list faults with two lines of settings. See the [plan](../roadmap/0.9-tooling.md). | High | Build either later. Both only add. |
| 2026-12-27 | A run that records cases again refuses a changed exit code, a changed answer of `run` and fewer proofs or counterexamples. A new fault found by `test` or `prove` is let through. A program that proves now is refused too, until its `code` file is deleted. | The replay compares bytes, so a lost proof and a new message looked alike to whoever records. The new default bound recorded 244 cases again, and only a script written for the occasion showed that no verdict was lost. See the [1.0 plan](../roadmap/1.0-stable.md). | High | Remove `keeps_promise` from `tests/golden.rs`. The crate does not depend on it. |
| 2026-12-27 | `test` gets a third pass that leads inputs to rows of called functions. | It finds a wrong claim about the first real program that 10000 inputs missed, the last of the ten wrong study programs, and 7 to 10 more of 818 planted mistakes in each of three samples. None is lost. `test` over the 56 correct programs takes 12 s instead of 5 s. See the [record](generated-inputs.md). | High that it helps, medium for its order | Remove `third_pass` and record the changed cases again. |
| 2026-12-27 | 1.0 does not wait for the deferred row 0.8. | Speed changes no meaning, so it can come after a freeze. | High | Restore the dependency in the [roadmap](../ROADMAP.md). |
| 2026-12-27 | Nothing is frozen or promised. The agent leaves this to the owner with a [draft](../design/compatibility.md). | A promise to users cannot be taken back, and the [readiness review](../design/readiness.md) names five gaps that only the owner can close. | High | Not needed. |

## Decided by the owner on 2026-12-27

The owner agreed to what the agent recommended after the [readiness review](../design/readiness.md).

- **Version control.** A repository with a private remote as a backup. `scripts/check` is the gate, and a commit runs it.
- **Backend version.** `prove` warns on stderr when the backend is not the tested version. No exit code and nothing in the JSON output changes.
- **Companions.** The files under `proofs/` are built into the binary. The tool reads none while it runs, so the binary can be moved and a companion cannot be exchanged after the build. A changed one takes a new build. How a companion attaches to a program is unchanged.
- **1.0.** The [promise](../design/compatibility.md) is not given until the other gaps are settled.

The license was still open then.

## Decided by the owner on 2026-12-28

These are the decisions the [draft promise](../design/compatibility.md) would make hard to undo. The owner confirmed 1 to 5, 7 and 8 as how the language works now, and agreed to 6. **Nothing is frozen by this, and each can still be changed until the promise is given.**

| # | Decision | Before a freeze |
|---|---|---|
| 1 | A match row with a bare name binds its subject, and a function without parameters serves as a constant. | Ready |
| 2 | A list costs one step per 16 elements. | Ready. Limits could only rise later |
| 3 | The default bound of `test` is 500, and its second and third pass stay. | The number was chosen on ten programs. The draft promises only that faults of the suite stay found |
| 4 | The proposed list measure and the induction for a stated fact stay in the translation. | The induction has less evidence than the measure. The draft promises only that proved programs of the suite stay proved |
| 5 | 1.0 comes without imports, type parameters, state and marks for effects. | Open. The programs so far are small, and most were written to fit the language. One larger program that needs shared definitions should test this first |
| 6 | `use`, `let`, `otherwise` and `import` are reserved and have no meaning yet. | Built on 2026-12-28. No program of the corpus used them as names. `otherwise => x` as the only row of a match was valid before and is now rejected. Until a freeze a word can be freed by taking it out of `KEYWORDS` |
| 7 | `prove` does not report single obligations of an unproved program as proved. | Ready. A new `kind` in the JSON output would wait for 2.0 |
| 8 | Companions attach by name. | Stays out of the promise |

The same day the owner told the agent to prepare the source for opening:

- **License.** Apache-2.0, as the agent recommended.
- **Backend.** The documents may name Dafny, since nobody could run `prove` without knowing it. The output of the tool still does not name it.
- **Name.** Rulebound, with the file ending `.rule`. The tool was called `contractlang` and its files ended in `.cl`. Older records use the new names, also where they speak of the first implementation.
