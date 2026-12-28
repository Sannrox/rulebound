# Benchmarks

Run everything at the project root.

## Fixed set

The original 17 programs are the 7 gallery files under `examples/` and the 10 files under `examples/stress/`. The 0.1 baseline was 12 proved and 5 unresolved. Since P1 it is 15 proved and 2 unresolved. Never edit these programs to improve a number. An updated copy kept outside those two directories is a changed program and is reported apart from this set.

## Commands

```
cargo test
cargo clippy --all-targets -- -D warnings
cargo build --release
for f in examples/*.rule examples/stress/*.rule
do
  target/release/rulebound check "$f"
  target/release/rulebound test "$f"
  target/release/rulebound prove "$f"
done
```

`cargo test` includes the replay of the recorded cases in `tests/golden/cases`. An intended change of behavior is recorded with `GOLDEN_BLESS=1 cargo test --test golden`, as the head of `tests/golden.rs` describes, and every rewritten case is listed in the task entry that caused it.

Per program notes for the 10 stress programs are in [the stress report](../design/stress.md). Its counts cover only those 10, so the 17 program totals combine it with the gallery runs.

## Reading results

- Default bound is 500 generated candidates per function, helpers included. It was 250 until 2026-12-27, and every table before that date was measured at 250. Candidates and admitted calls are different numbers, so report both. A run with another `--bound` is a different run and gets labeled.
- Record the check, test and prove status of every file. The 0.1 baseline had exactly five unresolved programs, `bracket_scan`, `caret_pick`, `lift_next_stop`, `parcel_check_digit` and `shift_rest`. Since P1 exactly two are expected, `bracket_scan` and `parcel_check_digit`.
- A skipped proof test is reported as skipped and earns no green credit.
- Backend unavailable means `prove` exits 3 with a diagnostic and the result is unresolved. It is no fault and no proof.
- Unresolved with exit 3 also covers a timeout and a program with no valid generated inputs.
- A demonstrated fault exits 1.
- Mutations check soundness. Each new proof needs a deliberately wrong variant that stays unproved, like the graph variant that drops all neighbors.

## Before 0.2 (2026-12-20)

Fresh rerun of the commands above at the default bound of 250. All 17 programs passed `check`. Admitted is the admitted call count of the `test` run, helpers included, and the before column sums to 14615. The admitted after column is the G2 rerun on 2026-12-20 and sums to 15262. Only `shift_rest` moved and no program dropped. The proof after column is the P1 rerun on 2026-12-20, with 15 proved and 2 unresolved.

| Program | Passed | Admitted before | Admitted after | Proof before | Proof after |
|---|---|---|---|---|---|
| graph | 2 | 1240 | 1240 | proved | proved |
| payment | 4 | 250 | 250 | proved | proved |
| search | 3 | 502 | 502 | proved | proved |
| seat | 13 | 1780 | 1780 | proved | proved |
| sort | 2 | 156 | 156 | proved | proved |
| transfer | 2 | 500 | 500 | proved | proved |
| withdrawal | 2 | 250 | 250 | proved | proved |
| bracket_scan | 9 | 1444 | 1444 | unresolved | unresolved |
| canal_lock | 11 | 168 | 168 | proved | proved |
| caret_pick | 10 | 2280 | 2280 | unresolved | proved |
| crate_split | 9 | 510 | 510 | proved | proved |
| fifo_lots | 7 | 1310 | 1310 | proved | proved |
| lift_next_stop | 7 | 1940 | 1940 | unresolved | proved |
| parcel_check_digit | 12 | 448 | 448 | unresolved | unresolved |
| run_length | 7 | 278 | 278 | proved | proved |
| shift_rest | 8 | 637 | 1284 | unresolved | proved |
| token_bucket | 8 | 922 | 922 | proved | proved |

Within `shift_rest`, `main` admits 3 of 30 generated inputs and `find` admits 1 of 250. Both ratios are the before values for G2. After G2, `main` admits 25 of 30 and `find` admits 13 of 250. The first failing G1 probe prints `FAIL: no admitted main case with pairwise distinct shifts produced Clash(0, 2) or Clash(1, 2)`.

## Unfamiliar set (2026-12-20)

Ten programs under `examples/unfamiliar/`, written for X1 from the specification and gallery alone and run once before any tuning. They are reported apart from the fixed 17. All ten pass `check` and `test`. 116 examples pass, 10903 calls are admitted and 4 of 10 prove. Findings are in [the unfamiliar report](../design/unfamiliar.md). They informed R1, so they are no longer unseen. Run them with the loop above over `examples/unfamiliar/*.rule`.

| Program | Passed | Admitted | Proof |
|---|---|---|---|
| 01_thermostat | 10 | 1206 | proved |
| 02_circuit_breaker | 12 | 1218 | proved |
| 03_election_tally | 12 | 1861 | unresolved |
| 04_line_wrap | 11 | 1358 | proved |
| 05_calendar_date | 14 | 352 | unresolved |
| 06_access_policy | 10 | 1254 | unresolved |
| 07_stack_calculator | 12 | 1077 | proved |
| 08_config_merge | 10 | 1113 | unresolved |
| 09_parking_tariff | 13 | 332 | unresolved |
| 10_packet_reassembly | 12 | 1132 | unresolved |

## Unseen programs

The ten future programs are written after a change lands and run once to measure generalization. Report them apart from the fixed 17. A program that informs a change leaves the unseen set for good.

They were written on 2026-12-26 for U1 and are in `examples/unseen/`. All ten prove, with 77 examples and 30058 admitted calls at a bound of 250. See the [study](../design/unseen.md). They informed the default bound and the decision on 0.5, so they are no longer unseen, and the next measurement needs new ones.

### Default bound 500 (2026-12-27)

| Measured on | Bound 250 | Bound 500 | Bound 1000 |
|---|---|---|---|
| Wrong versions of the study found by `test`, of 10 | 6 | 9 | 9 |
| The same found by `prove`, of 10 | 5 | 7 | not measured |
| `test` over 53 programs, seconds | 2.7 | 4.6 | 7.7 |

Of the 1698 recorded cases 244 changed. In 242 only counts differ. The other two are the text and JSON form of the wrong variant `skipped_row`, where `prove` now also finds a counterexample for `find`. No program lost a proof.

## Comparison copies for C2 (2026-12-20)

`examples/variants/` holds copies of six unfamiliar programs that use `all`, `any`, ranges and two-sided slices. They are changed programs and are reported here, apart from the 27. The originals are untouched. Run the commands above on `examples/variants/*.rule`.

| Program | Functions | Lines | Examples | Admitted | Proof, original | Proof, copy |
|---|---|---|---|---|---|---|
| 02_circuit_breaker | 9 to 8 | 61 to 57 | 12 | 1218 to 1188 | proved | proved |
| 03_election_tally | 14 to 10 | 68 to 51 | 12 | 1861 to 1282 | unresolved, 3 open | unresolved, 2 open |
| 04_line_wrap | 8 to 6 | 42 to 35 | 11 | 1358 to 858 | proved | proved |
| 06_access_policy | 7 to 7 | 39 to 38 | 10 | 1254 to 1254 | unresolved, 2 open | proved |
| 08_config_merge | 11 to 9 | 64 to 55 | 10 | 1113 to 860 | unresolved, 3 open | unresolved, 1 open |
| 10_packet_reassembly | 9 to 5 | 45 to 31 | 12 | 1132 to 240 | unresolved, 7 open | unresolved, 2 open |
| Total | 58 to 45 | 319 to 267 | 67 | 7936 to 5682 | 2 proved | 3 proved |

- Lines are lines of code without comments and examples. Every example of an original passes unchanged in its copy.
- Admitted calls fall because every function gets its own generated inputs and the copies have 13 fewer functions. A function that is in both admits the same calls in both.
- Open after: `tally` ensures 2 and `main` ensures 1 in program 03, `main` ensures 1 in program 08, and in program 10 the termination of `drain` and the preconditions of its recursive call.

## Comparison copies for M2 (2026-12-21)

Four more copies under `examples/variants/` use a body as the result of a row and the test `is`. The six copies of C2 are unchanged.

| Program | Functions | Lines | Examples | Admitted | Proof, original | Proof, copy |
|---|---|---|---|---|---|---|
| caret_pick | 10 to 8 | 38 to 38 | 10 | 2280 to 1780 | proved | unresolved, 1 open |
| bracket_scan | 15 to 13 | 77 to 69 | 9 | 1444 to 1414 | unresolved, 1 open | unresolved, 1 open |
| 01_thermostat | 6 to 4 | 39 to 40 | 10 | 1206 to 931 | proved | proved |
| 07_stack_calculator | 8 to 7 | 56 to 54 | 12 | 1077 to 1047 | proved | proved |
| Total | 39 to 32 | 210 to 201 | 41 | 6007 to 5172 | 3 proved | 2 proved |

- Every example of an original passes unchanged in its copy, and a function that is in both admits the same calls in both.
- The copy of `caret_pick` is open on `best` ensures clause 1. It drops `newer` and `later`, which `proofs/best.dfy` names, so the companion does not apply. Attachment by name was kept by an agent decision, see [decisions](../decisions/README.md).
- In `01_thermostat` the two `ensures` of the folded `keep_or_stop` moved to `main`, as four clauses, and prove.

### Generated inputs reach a nested body less often

A helper gets its own generated inputs. A nested body gets only the inputs of its function that take its row.

| Copy | Nested body | Admitted inputs that enter it | Helper it replaced |
|---|---|---|---|
| caret_pick | `best`, the match on the rest | 33 of 250 | `newer`, 250 |
| caret_pick | `best`, the innermost body | 10 of 250 | `later`, 250 |
| 01_thermostat | `main`, the Idle row | 135 of 181 | `from_idle`, 135 |
| 01_thermostat | `main`, the Heating and Cooling rows | 46 of 181 | `keep_or_stop`, 140 |
| bracket_scan | `scan`, the match on the token | 97 of 149 | `opens` and `closes`, 15 each |

This costs detections. The review planted a gap that needs particular data, 40 times in each helper and 40 times in the body that replaced it, and ran `test` without the examples.

| Family | Original, bound 250 | Copy, bound 250 | Copy, bound 1000 | Copy, bound 4000 | Copy, `prove` names the body |
|---|---|---|---|---|---|
| caret_pick, row that replaces the pick | 20 of 20 | 0 | 0 | 0 | 20 |
| caret_pick, row that keeps the pick | 17 of 20 | 3 | 7 | 7 | 20 |
| 01_thermostat, row that keeps running | 20 of 20 | 9 | 18 | 20 | 20 |
| 01_thermostat, row that stops | 20 of 20 | 15 | 18 | 20 | 20 |

- A larger bound recovers program 01 and not `caret_pick`, so no budget rule closes the gap.
- `prove` reports the coverage obligation of the nested body as unresolved for all 80, with its line. That is a flag and no counterexample.
- Single mutations that break an `ensures` on common inputs are caught equally on both sides: 46 of 49 in the originals and 46 of 49 in the copies.
- So a part of a table that needs its own generated tests stays a function. Reaching every row with generated inputs is a candidate for a later milestone, listed in the [0.3 plan](../roadmap/0.3-expressiveness.md).

## Comparison copies for A2 (2026-12-21)

Five more copies under `examples/variants/` use `*`, `/`, `%`, `min` and `max`. The ten earlier copies are unchanged.

| Program | Functions | Lines | Examples | Admitted | Proof, original | Proof, copy |
|---|---|---|---|---|---|---|
| crate_split | 5 to 3 | 44 to 27 | 9 to 6 | 510 to 310 | proved | proved |
| lift_next_stop | 11 to 9 | 52 to 46 | 7 | 1940 to 1740 | proved | proved |
| parcel_check_digit | 9 to 7 | 45 to 35 | 12 to 11 | 448 to 428 | unresolved, 1 open | unresolved, 1 open |
| 05_calendar_date | 8 to 7 | 42 to 36 | 14 | 352 to 252 | unresolved, 1 open | unresolved, 1 open |
| 09_parking_tariff | 8 to 5 | 49 to 30 | 13 to 12 | 332 to 122 | unresolved, 2 open | unresolved, 2 open |
| Total | 41 to 31 | 232 to 174 | 55 to 50 | 3582 to 2852 | 2 proved | 2 proved |

- The five examples that are gone called a removed helper and nothing else, as the [record](../decisions/arithmetic.md) says. One of them, on `started_hours` in program 09, tested the rounding up formula at 119, 120 and 121 minutes. The copy tests that formula through `main` at 60 and 61 only.
- A function that is in both admits the same calls in both. The totals fall by the calls of the removed helpers.
- Arithmetic closes no proof, as the record predicted. The four open obligations are the same before and after.
- `proofs/nearest.dfy` applies to the copy of `lift_next_stop` unchanged.
- Two runs that exhaust the step budget on the originals finish on the copies: a date in year 9999 in program 05, and a stay of 50000 minutes in program 09, which costs 70000.

## Copies in today's language (2026-12-21)

Task C0 of the [0.4 plan](../roadmap/0.4-verification.md) changed nine copies and no line of the crate. A missing fact became one more `ensures` on the helper it is about, and recursive tests were written with `all` and `any`. `shift_rest` is a new copy, so there are 16.

| Copy | Change | Proof before | Proof after |
|---|---|---|---|
| 03_election_tally | One `ensures` on `zeros`. A test `top`, used in one `requires` and one `ensures` of `lead` | unresolved, 2 open | proved |
| 05_calendar_date | Two `ensures` on `days_before` | unresolved, 1 open | proved |
| 08_config_merge | One `ensures` on `walk` | unresolved, 1 open | proved |
| 09_parking_tariff | One `ensures` each on `charge` and `uncapped` | unresolved, 2 open | unresolved, 1 open |
| 10_packet_reassembly | Three `ensures` on `remove` | unresolved, 2 open | unresolved, 1 open |
| parcel_check_digit | One `ensures` on `full` | unresolved, 1 open | proved |
| caret_pick | `none_allowed` and `none_newer` written with `all` | unresolved, 1 open | proved |
| lift_next_stop | `any_ahead` with `any`, `no_closer` with `all`, the helper `strictly` gone | proved with a companion | proved alone |
| shift_rest, new | `quiet`, `rested` and `calm_rows` with `all`, the helper `free_of` gone | original proved with a companion | proved alone |

- **Proved.** 13 of 16 copies, where 7 of 15 proved before. Open as `prove` names them: `never_cheaper` ensures 1 in program 09, the termination of `drain` in program 10 and `main` ensures 3 in `bracket_scan`. Behind the failed termination of `drain` at least one more postcondition is open.
- **Companions.** No copy uses one. The originals use four, 514 lines. `graph` has no copy: with its tests written with `all` it still needs the measure and the reachability proof of its companion, 281 lines.
- **A companion attaches by name.** Rewriting a test in place leaves its name, so the companion still attaches and the copy proves with it and without it. The kept copies of `lift_next_stop` and `shift_rest` each drop one helper that had no clause and no example, which detaches the companion.
- **Cost.** Every example and every clause of a copy stays. `lead` in program 03 now requires `top` and admits 11 generated calls where it admitted 122.
- **Checked beyond the replay.** Ten wrong variants of the added or rewritten clauses, at least one per copy, are each rejected by a counterexample. The old and the new form of each rewritten test agree on generated inputs at a bound of 2000.
- With a copy in place of its original, 24 of the 27 programs prove, where 19 proved before 0.3.

## Copies after the two inference rules (2026-12-21)

Tasks I2 and T2 of the [0.4 plan](../roadmap/0.4-verification.md) added two rules to the translation and changed two copies.

| Copy | Change | Proof before | Proof after |
|---|---|---|---|
| 10_packet_reassembly | One clause of `remove` written with `any`. The translation now proposes `len(held)` as the measure of `drain`. | unresolved, 1 open and more hidden | proved |
| 09_parking_tariff | The fact `charge_grows`, four lines, named in the guard of `never_cheaper`. The translation gives the fact an induction. | unresolved, 1 open | proved |

- 15 of 16 copies prove. The one open obligation is `main` ensures 3 of `bracket_scan`, which needs a proof of about 100 lines by hand.
- With a copy in place of its original, 26 of the 27 programs prove, where 19 proved before 0.3. One companion is in use, for `graph`, where four were.
- The emitted source of every file where neither rule fires is unchanged. The measure fires on `drain` only. The induction fires on the three facts of programs 06 and 09, on their copies and on `charge_grows`.
- Program 09 admits 128 generated calls where it admitted 122, the 6 of the new fact.

## Generated inputs after the second pass (2026-12-21)

Task R1 of the [0.4 plan](../roadmap/0.4-verification.md). `test` searches every body under a row, and every body with a row no input took, a second time. Measured with the examples removed, so that only generation counts.

| Set | Before | After |
|---|---|---|
| 80 planted gaps in the copies, of which 77 can fail | 27 | 66 |
| The same 80 in the helpers of the originals | 77 | 77 |
| 49 single mutations in the copies | 38 | 45 |
| 49 single mutations in the originals | 40 | 40 |
| A second set of 64 gaps in six programs | 39 | 60 |

| Group | Tried before | Tried after | Admitted before | Admitted after | Functions changed |
|---|---|---|---|---|---|
| 27 programs, 205 functions | 34445 | 34786 | 26165 | 26434 | 2 |
| 16 copies, 119 functions | 20263 | 24761 | 14687 | 18868 | 12 |

- No count falls. The two functions of the 27 programs are `main` of program 05, now 267 tried and 199 admitted where it had 30 and 1, and `charge` of program 09, now 354 and 100 where it had 250 and 29.
- `prove` and its witness lines are unchanged.
- The loss M2 measured is mostly made up: `test` finds 66 of the 77 gaps that can fail in a nested body, and 77 of the 80 in the helpers.


## Exit evidence of 0.4 (2026-12-26)

Task X2 of the [0.4 plan](../roadmap/0.4-verification.md), measured with fresh runs over the 27 programs and 16 copies.

| Manual hints | At the close of 0.2 | Now, with a copy in place of its original |
|---|---|---|
| Companions in use | 4 | 1, for `graph` |
| Lines | 514 | 281 |
| Directives | 48 | 22 |
| Programs proved, of 27 | 19 | 26 |
| Open obligations | 20 | 1, `main` ensures 3 of `bracket_scan` |

- The fall comes from the copies. The untouched originals still use the four companions and still prove 19 of 27, by the rule that they are never edited.
- **Wrong variants.** The recorded cases hold 19 wrong variants under a `wrong` name. None proves and each is rejected by a concrete failing input. `test` or `prove` finds that input for 17. For `oldest_pick` and `rare_input` generation misses it and a recorded `run` gives it.
- **Counterexamples reproduce.** The recorded `test` and `prove` cases report 99 distinct counterexamples. Each call, written as an `example` in its program without the other examples, fails again under `check` with the same category. The replay suite also finds the same text on every run.

## Mutated programs (2026-12-27)

| Run | Size | Result |
|---|---|---|
| Parse, check, run, search and translate mutated recorded sources, with overflow checks | 3.6 million sources, of which 303 thousand pass the checker | No panic |
| Prove programs of the corpus with one operator, literal or clause changed, then search each proved one at a bound of 4000 | 1741 proved over five seeds, 1708 open | No proved program has a counterexample |
| The same with a harness that also counts what it could not search, and with the two copies of the study | 321 proved over three seeds, 269 open | No proved program has a counterexample. 1 search did not run to its end |

- The first run is the test `mutated_programs_never_panic` with `FUZZ_ROUNDS=600000` and six seeds. `cargo test` runs 3000 rounds of it. A planted division by zero in the checker is caught.
- The second is kept as a [sketch](../decisions/sketches/soundness/proved_mutants.rs). Seeds were run apart, so a mutant can be counted more than once. 4816 further mutants fell to a quick search before the backend saw them. One in eight skipped that search, so that false programs reached the backend too.
- The first five seeds counted a program as proved when the backend accepted it, and passed over a deep search that stopped early. The later three count both apart: 2 further programs were accepted by the backend and withheld by `prove`, since its own search did not vouch for them.
- Neither is a proof that the translation is right. The deep search sees small inputs only.
