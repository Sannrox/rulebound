# Collection operations on six programs

**Read with the record.** This is the report as written against the first draft of [the record](../../collection-operations.md). The record was revised from it afterwards and again after an independent review. A problem listed here is either answered in the record or named there as a cost or a limit. The sketches cannot be parsed or run by the tool, since the syntax is not built.

Evidence for [the collection operations record](../../collection-operations.md), gathered 2026-12-20. Nothing here was built. Six programs from `examples/unfamiliar/` were rewritten by hand with `all`, `any`, ranges and two-sided slices. The proof source the tool would emit was written by hand from `rulebound emit` and given to the backend. `sum` and `count` were not used.

The rewritten programs cannot run today. No example in them was executed. The check that a rewrite kept its meaning is `equivalence.dfy`.

## Files

| File | Content |
|---|---|
| `NN_name.rule` | The program in the proposed syntax |
| `NN_name.dfy` | Its proof source, translated by the table in the record and nothing else |
| `equivalence.dfy` | Induction lemmas: each removed recursive helper equals its replacement |
| `variants/04_line_wrap.read_checks.dfy` | Program 04 with a checked assertion at each read of a refined element |
| `variants/06_access_policy.any_element.dfy` | Program 06 with `any` in element form |
| `variants/03_election_tally.added_clause.dfy`, `variants/08_config_merge.added_clause.dfy` | One contract clause added. Outside the task, see below |
| `variants/variants.py` | Writes four translation forms of every program for comparison |
| `probes/` | Four small files behind the translation findings |

## How to rerun

From the project root. The backend writes nothing next to its input.

```
B=.tmp/spikes/cases/.local/backend
target/release/rulebound emit examples/unfamiliar/04_line_wrap.rule > /tmp/before.dfy
$B verify /tmp/before.dfy --verification-time-limit 20 --cores 1
$B verify decisions/sketches/collection/04_line_wrap.dfy --verification-time-limit 20 --cores 1
$B verify decisions/sketches/collection/equivalence.dfy --verification-time-limit 20 --cores 1
python3 decisions/sketches/collection/variants/variants.py decisions/sketches/collection /tmp/forms
```

Add `--show-hints` to see the trigger the backend picks for each quantifier.

## Results

Lines are non-blank lines that are neither comments nor examples. Backend columns give verified, errors and wall seconds from one run. The backend stops at 5 errors per function, so the error counts of program 10 may be low. "After" is the translation by the record's table alone.

| Program | Functions | Recursive | Lines | Backend before | Backend after | Proof before | Proof after |
|---|---|---|---|---|---|---|---|
| 02_circuit_breaker | 9 to 8 | 3 to 1 | 61 to 57 | 10, 0, 1.1 s | 9, 0, 0.9 s | Proved | Proved |
| 03_election_tally | 14 to 10 | 10 to 4 | 68 to 51 | 12, 8, 1.1 s | 9, 5, 1.1 s | Open: `bump` ensures 3, `tally` ensures 2, `main` ensures 1 | Open: `tally` ensures 2 on the `zeros` row only, `main` ensures 1 |
| 04_line_wrap | 8 to 6 | 7 to 4 | 42 to 35 | 10, 0, 1.0 s | 7, 1, 1.0 s | Proved | **Open: `greedy` reads, slices and calls are defined** |
| 06_access_policy | 7 to 7 | 2 to 1 | 39 to 38 | 6, 2, 1.0 s | 6, 2, 1.0 s | Open: `deny_only_removes` ensures 1, `order_free` ensures 1 | Open: the same two |
| 08_config_merge | 11 to 9 | 4 to 1 | 64 to 55 | 10, 3, 1.1 s | 9, 1, 1.1 s | Open: `walk` ensures 2, `walk` ensures 4, `main` ensures 1 | Open: `main` ensures 1 |
| 10_packet_reassembly | 9 to 5 | 7 to 2 | 45 to 31 | 7, 11, 1.4 s | 5, 4, 0.9 s | Open: `all_present` termination, `main` calls, `main` ensures 4, 5 and 6, `drain` termination, `drain` calls | Open: `drain` termination, `drain` calls (requires 1 and 2 of the recursive call) |
| Total | 58 to 45 | 33 to 13 | 319 to 267 | | | 2 proved | 1 proved |

Program 04 was proved and is open under the table translation. That is a regression and it is reported as one. Two changes to the translation, described below, give this instead:

| Program | Change | Backend | Proof |
|---|---|---|---|
| 04_line_wrap | Checked assertion at each read of a refined element | 8, 0, 1.0 s | Proved |
| 06_access_policy | `any` in element form | 8, 0, 0.9 s | Proved, was open before the rewrite |

With both changes 3 of 6 prove (02, 04, 06) against 2 of 6 today (02, 04). The other three stay open with fewer obligations: 3 to 2, 3 to 1 and 7 to 2.

No backend warning appeared for any of the six programs in the table translation.

## X1 helpers

Twenty recursive functions lose their recursion. Nineteen are among the 23 that X1 counted, which matches the record. The twentieth is `greedy`, which X1 did not count.

A helper was inlined when it is used once or its test is one comparison or one membership. It stays as a one-row function when an example calls it, when it is used three times or more, when its test reads another position of the list, or when it sits under a second quantifier.

| Item | Program | Gone, inlined | One-row function | Still recursive |
|---|---|---|---|---|
| C1 | 02 | `no_failure` | `in_order` | |
| C2 | 03 | `valid`, `some_winner`, `agrees` | `beats_rest` | |
| C3 | 03 | | | `count` |
| C4 | 03 | | | `zeros` |
| C5 | 03 | `same_prefix`, as a slice equality | `bump`, as three slices | |
| C6 | 04 | `each_fits`, `all_fit` | | `flatten` |
| C7 | 06 | | `any_match` | |
| C8 | 08 | `merged_exact`, `within` | `clashes_exact` | |
| C9 | 10 | `all_above`, `all_present`, `kept`, `subset` | `unique` | |
| C10 | 10 | | | `remove` |
| not in X1 | 04 | | `greedy` | |

No example line changed in any program. In C8 the length equality of the three lists is still written 4 times, down from 5.

## Translation findings

Four forms were run on all six programs. T1 is the record's table. T2 uses `forall x :: x in xs ==> T` for list binders. T3 and T4 are T1 and T2 with every test named as a ghost predicate. Cells are verified, errors.

| Program | T1 index | T2 element | T3 index, named | T4 element, named |
|---|---|---|---|---|
| 02 | 9, 0 | 9, 0 | 9, 1 | 9, 2 |
| 03 | 9, 5 | 9, 8 | 10, 8 | 10, 8 |
| 04 | 7, 1 | 5, 6 | 8, 5 | 8, 5 |
| 06 | 6, 2 | 8, 0 | 6, 2 | 7, 2 |
| 08 | 9, 1 | 8, 2 | 10, 2 | 10, 3 |
| 10 | 5, 4 | 5, 4 | 5, 7 | 5, 7 |

No single form is best on all six. The rules the build would need:

1. **`all` over a list: index form, test inline.** This is the table. The element form is worse on 03, 04 and 08, because a fact about `x in xs` is not used when the proof reads `xs[0]` or `xs[j]`.
2. **`any` over a list: element form, `exists x :: x in xs && T`.** The table's index form leaves both obligations of 06 open. The element form proves the whole program, including the two properties about `rules + [extra]` and `a + b` that were open before the rewrite. This rests on one program.
3. **Ranges: integer quantifier, test inline.** Works in all six programs.
4. **Do not name the test.** It is worse on five programs and no better on 06. Program 02 goes from proved to open. The generated predicate also needs every free name of the test and its range as a parameter, and the facts that make the test defined as preconditions. That is not a local rewrite. Wrapping the whole quantifier in a function, as `ordered` does and as the one-row helpers here do, works.
5. **Assert the refinement at each read of a refined element.** `(var c := xs[e]; assert V(c); c)`, the form the tool already uses for built records. Without it a test such as `width(lines[i - 1])` cannot establish the callee's precondition, and neither can `all(line in lines, width(line) <= w)` over a parameter (`probes/refined_read.dfy`). The head hint the tool emits today covers position 0 only. This is a checked assertion the tool can generate from types. It is not a lemma. With it on every read of program 04 the backend reports 8, 0.
6. **A range test that never reads its bound name directly gets no trigger.** `all(i in 0..len(xs) - 1, xs[i + 1] > 0)`, `all(i in a..b, i != x)` and `any(i in 0..n, i + i == m)` each draw the backend's warning, which the tool treats as a failed run for the whole program (`probes/triggers.dfy`, 8 warnings). None of the six programs has this shape. Naming the test removes the warning and leaves the fact unusable. The same property written as `all(i in 1..len(xs), xs[i] > 0)` proves all three uses (`probes/unused_fact.dfy`). The build needs a check-time rule for this shape.
7. **Slices need no bounds assertion.** `xs[..j]` and `xs[i..]` are checked by the backend. The tool asserts nothing for `xs[i:]` today, so the table's "with the bounds asserted first" describes nothing that exists.
8. **A list expression that is not a name** may be repeated in the quantifier or bound once. Program 10 gives the same result both ways.

## Equivalence

`equivalence.dfy` holds one induction lemma per removed helper and the backend reports 66 verified, 0 errors. All 20 are proved. None is only argued.

`in_order`, `no_failure`, `valid`, `beats_rest`, `some_winner`, `agrees`, `same_prefix`, `bump`, `each_fits`, `all_fit`, `greedy`, `any_match` in both forms, `clashes_exact`, `merged_exact`, `within`, `unique`, `all_above`, `all_present`, `kept`, `subset`.

Limits of these proofs:

- `all_present` needs a termination measure the tool cannot find today. The lemma supplies `hi - lo`.
- `beats_rest`, `some_winner` and `greedy` are proved as two implications. The lemma for `some_winner` uses the recursive `beats_rest`, which the lemma before it covers. Stated as one equivalence the backend fails, although it proves each direction. In each case the test calls a recursive function (`count`, `width`). `probes/recursive_test.dfy` reproduces it. The cause was not established.
- `width` is taken without its refinement precondition, so the lemma covers more inputs than the program admits.
- Inlining `all_present` drops its `requires lo <= hi`. At both uses an earlier clause gives that fact. On a reversed range the new form is true where the old one was a fault.

## Problems with the proposal

1. **The table translation breaks a proved program.** The record says each form is one the backend already receives. That holds for the shape and not for the result: program 04 goes from proved to open. Rule 5 above is missing from the record.
2. **The table has the weaker form for `any`.** Rule 2 above.
3. **The prior art take on naming the test does not carry over.** It silences the warning and nothing else. On real programs it loses proofs.
4. **A legal test can fail the whole run.** Rule 6 above. The "every element counts" rule says a test must be defined. It says nothing about a test that is defined and that the backend cannot use. The record's own example, `i == 0 or xs[i - 1] <= xs[i]`, is safe only because it also reads `xs[i]`.
5. **A range as a list value has no use in six programs.** Every range sits in a binder or after `in`. The table already treats those two places separately, so "a range is a list" is one rule on the surface and three in the translation. The fourth row, "a defined sequence", was not tested here because nothing called for it. Restricting ranges to binders and membership would cut that row.
6. **Ranges and slices disagree on reversed bounds.** `a..b` with `b < a` is empty. `xs[i:j]` with `j < i` is a fault. Inlining `all_present` silently removed a precondition for this reason.
7. **`count` is a trap.** Program 03 defines `count` and two examples call it. The record's sample renames it to `votes` without saying so. If item D is added later, `count` becomes reserved and this program breaks.
8. **The clash rule is unclear and stricter than today's rule.** It does not say whether a pattern variable of another row counts (the record's sample binds `w` in the `Tied` row while `Winner(w)` binds it in the row above), or a parameter of another function. Today a pattern variable may silently shadow a parameter.
9. **`..` reads badly after a field.** Program 10 has `w.next..result.next`. The record does not say whether spaces are allowed around `..`.
10. **"Evaluated once" and "with `xs[k]` for `x`" disagree** when the list is an expression such as `w.held + [seq]`. The table repeats it at every use.
11. **The element refinement of the bound name is promised and not translated.** The proposal says `x` has the element type with its refinement. The table has no row for how the proof learns it.
12. **X1 undercounted.** `greedy` is a recursive predicate of the same kind as `in_order` and was not among the 23. It is also the one that exposed problem 1.
13. **An empty list inside a test.** Inlining `clashes_exact(base, ours, theirs, [], 0)` would need `k in []`. The record does not say whether that has a type. The helper was kept and the question avoided.

## Outside the task

Two experiments add one contract clause each. They change what a function promises, so they are not part of the sketches.

- Program 08 with `ensures all(k in i..len(base), result.merged[k - i] == settled(merge3(base[k], ours[k], theirs[k]), base[k]))` on `walk`: 10 verified, 0 errors. X1 reports that `walk` could not state this fact, because the recursive helper spoke about the whole list.
- Program 03 with `ensures all(z in result, z == 0)` on `zeros`: `tally` proves and only `main` ensures 1 stays open.

## Not done

- The diagnostics section of the record was not exercised.
- No range was used as a list value.
- The cause of the failed equivalences with a recursive test was not found. Nor why a refined element read proves in a lemma and fails in a function body without the assertion.
- Fresh names in the hand translations (`k1`, `v_i`) do not follow the tool's shared counter. Obligation numbers are kept on surviving lines and have gaps.
- Rule 2 was tested on the one program that has `any` over a list.
