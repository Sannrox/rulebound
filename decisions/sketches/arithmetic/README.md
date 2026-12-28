# Arithmetic sketches (A1)

**Read with the record.** This is the report as written against the first draft of [the record](../../arithmetic.md). The record was revised from it afterwards and again after an independent review. A problem listed here is either answered in the record or named there as a cost or a limit. The sketches cannot be parsed or run by the tool, since the syntax is not built.

Evidence for [the arithmetic record](../../arithmetic.md), gathered 2026-12-20. Five programs are rewritten with items A, B and C and translated by hand for the backend. Nothing was built. The `.rule` files here do not run today.

Short answer: all 10 arithmetic helpers go, 58 of 232 lines go, and every divisor is positive without an extra clause. No open proof closes. The five programs have the same open obligations before and after.

## How to rerun

From the project root. `NAME` is one of `05_calendar_date`, `09_parking_tariff`, `crate_split`, `lift_next_stop`, `parcel_check_digit`.

```sh
BACKEND="$PWD/.tmp/spikes/cases/.local/backend"
SCRATCH="$(mktemp -d /tmp/cl-spike-a.XXXXXX)"

# Before: the source the tool sends today. For lift_next_stop this includes the companion.
target/release/rulebound emit examples/stress/crate_split.rule > "$SCRATCH/crate_split.dfy"
"$BACKEND" verify "$SCRATCH/crate_split.dfy" --verification-time-limit 20 --cores 1

# After: the hand translation of the sketch.
"$BACKEND" verify decisions/sketches/arithmetic/NAME.dfy --verification-time-limit 20 --cores 1

# The table of cases and the probes.
"$BACKEND" verify decisions/sketches/arithmetic/probes/table_check.dfy --verification-time-limit 20 --cores 1
```

Each `NAME.dfy` is the output of `emit` on the original with only the rewritten expressions changed and the removed functions deleted. Obligation comments `/*#n*/` keep their numbers. A division or remainder is written `(var d1 := B; assert d1 > 0; /*#new divisor is positive*/ (A / d1))`, the shape the tool uses today for a built value that must satisfy its type.

## Results

Lines are non-blank lines that are neither comments nor examples. Backend results are `verified, errors` at a 20 second limit. Wall time is the middle of 3 runs.

| Program | Functions | Lines | Backend before | Backend after | Proof before | Proof after | Stable over 3 runs |
|---|---|---|---|---|---|---|---|
| `05_calendar_date` | 8 to 7 | 42 to 36 | 8, 1 in 0.88 s | 7, 1 in 0.86 s | Open: `day_of_year` ensures clause 1 (`#51`) | Open: the same clause | Yes |
| `09_parking_tariff` | 8 to 5 | 49 to 30 | 8, 2 in 0.88 s | 4, 2 in 0.78 s | Open: `main` ensures clause 4 (`#61`), `never_cheaper` ensures clause 1 (`#69`) | Open: the same two clauses | Yes |
| `crate_split` | 5 to 3 | 44 to 27 | 7, 0 in 0.83 s | 5, 0 in 0.79 s | Proved | Proved | Yes |
| `lift_next_stop` | 11 to 9 | 52 to 46 | 20, 0 in 1.23 s, with the companion | 18, 0 in 1.20 s, with the companion unchanged | Proved | Proved | Yes |
| `parcel_check_digit` | 9 to 7 | 45 to 35 | 10, 1 in 0.93 s | 8, 1 in 0.92 s | Open: `main` ensures clause 2 (`#8`) | Open: the same clause | Yes |
| Total | 41 to 31 | 232 to 174 | | | 2 of 5 proved | 2 of 5 proved | |

- A run with `--verification-time-limit 60` gave the same counts for every file. No run printed a warning.
- "Proved" after means the backend ended with 0 errors and no warnings on the hand translation. The tool also needs admitted witnesses and no counterexample, which cannot be run on a sketch.
- The 14 new divisor assertions (3, 1, 1, 0 and 9 per program) all verify.
- The before column matches `rulebound prove` on the originals: exit 3, 3, 0, 0, 3 with the clauses named above.

### Why the open clauses stay open

- `05` `day_of_year` clause 1: X1 reads it as `days_before` unfolded eleven times. The result did not move when `rem` went.
- `09` `main` clause 4 needs `charge` to promise `result <= uncapped(t, minutes)`, which it does not, so the fact about the recursion is not available in `main`. This is probed below. `never_cheaper` needs `charge` to be monotonic, an induction over two stays that cannot be stated. That is X1's reading and was not probed further.
- `parcel` `main` clause 2 relates `full(code)` to `weighted(init(code))` and `last(code)`. My reading is that this needs an induction over the list. It was not probed.

The operators do change what a hint could do. Probe `park_after_plus_clause_and_fact2.dfy` adds one clause to `charge` (`ensures result <= uncapped(t, minutes)`) and one stated fact (`uncapped(t, minutes) == uncapped(t, minutes - 1440) + 24 * t.hourly`). Then `main` clause 4 verifies and only `never_cheaper` stays open. With the helpers the same fact is itself rejected (`park_before_plus_clause_and_fact2.dfy`). The language has no place to state such a fact, so this stays a probe.

## What is gone

| Item | Gone | Call sites now |
|---|---|---|
| A1, `rem` in 05 | The helper and its 3 clauses | `y % 4`, `y % 100`, `y % 400` in `leap` |
| A2, the law of `rem` | Nothing left to write. The law is the definition of `%` and the backend confirms it, see the table check. | |
| A3, `times` in 09 | The helper and its 4 clauses | `24 * self.hourly` in `Fair`, the product in `uncapped` |
| A4, `started_hours` in 09 | The helper and its 3 clauses | `(minutes + 59) / 60` in `uncapped` |
| A5, `least` in 09 | The helper and its 2 clauses | `min(uncapped(t, minutes), t.cap)` |
| `times` in `crate_split` | The helper and its 6 clauses | 8 products, 6 of them `s.layers * s.items_per_layer` |
| `share` in `crate_split` | The helper and its 5 clauses | `loadable(s) / s.crates` |
| `least`, `most` in `lift_next_stop` | Both helpers | `min(a, b)` and `max(a, b)` in `closer`, which stays |
| `mod10`, `odd`, the triple sum in `parcel_check_digit` | Both helpers and their 3 clauses | `x % 10` 5 times, `len(ds) % 2` 4 times, `3 * ds[0]` 2 times |

The record counts 8 helpers. `parcel_check_digit` adds 2, so 10 go.

Every divisor is a positive literal (4, 100, 400, 60, 10, 2) or `s.crates`, whose type `Crates` says `self > 0`. No guard or clause had to be added. Probe `crate_zero_crates.dfy` lets `Crates` be zero and the divisor assertion fails, as it should.

Examples restated, 5 in all. Every other example line is byte for byte the original.

| Program | Before | After |
|---|---|---|
| `09_parking_tariff` | `example started_hours(119) == 2 and started_hours(120) == 2 and started_hours(121) == 3` | `example (119 + 59) / 60 == 2 and (120 + 59) / 60 == 2 and (121 + 59) / 60 == 3` |
| `crate_split` | `example times(0, 5) == 0` | `example 0 * 5 == 0` |
| `crate_split` | `example share(35, 3) == 11` | `example 35 / 3 == 11` |
| `crate_split` | `example share(2, 3) == 0` | `example 2 / 3 == 0` |
| `parcel_check_digit` | `example mod10(70) == 0` | `example 70 % 10 == 0` |

## Contracts restated

No `requires` or `ensures` on a remaining function changed its text. Four definitions that contracts read were restated.

| Where | Restated as | Same meaning | Stronger exact form |
|---|---|---|---|
| `Fair` in 09 | `self.cap <= 24 * self.hourly` | Yes | Already exact |
| `uncapped` in 09, read by `main` clause 4 | `(minutes + 59) / 60 * t.hourly` | Yes | Already exact |
| `fits_shipment` in `crate_split` | The same six conjuncts with `*`, the last two `s.crates * k.per_crate <= k.packed` and `k.packed < s.crates * (k.per_crate + 1)` | Yes | `k.per_crate == k.packed / s.crates` can replace the last two. See below. |
| `check`, `weighted`, `full` in `parcel_check_digit`, read by `main` clause 2 | `% 10`, `% 2 == 1`, `3 * ds[0]` | Yes | Already exact |

"Same meaning" is checked in `probes/equiv.dfy`, which copies the removed helpers from the emitted originals and proves each equal to its operator form for the divisors the programs use: 35 verified, 0 errors.

The exact form for `crate_split` is equivalent in mathematics, since `crates > 0`. The sketch keeps the two inequalities. `probes/crate_exact.dfy` uses the exact form and also proves: 5 verified, 0 errors. The backend proves that the exact form gives the two inequalities. It does not prove the other direction for an arbitrary positive divisor (`probes/crate_equiv.dfy`, 1 error), only with the bound `crates <= 4`. So the exact form is the better contract for a caller: it yields both, and it reads as what the comment says.

## Table check

`probes/table_check.dfy` has one lemma per row: 39 verified, 12 errors, the same on 3 runs and at 60 seconds. All 12 errors are expected or explained below. No row of the table is wrong.

| Row | Result |
|---|---|
| `7 / 2`, `7 % 2` | Confirmed `3`, `1` |
| `-7 / 2`, `-7 % 2` | Confirmed `-4`, `1`. The answers of rounding toward zero (`-3`, `-1`) are rejected. |
| `-(7 / 2)` | Confirmed `-3` |
| `-6 / 2`, `-6 % 2` | Confirmed `-3`, `0` |
| `-1 / 2`, `-1 % 2` | Confirmed `-1`, `1` |
| `0 / 5`, `0 % 5` | Confirmed `0`, `0` |
| `7 / 0`, `7 % 0`, `0 / 0` | Rejected by the backend itself as a possible division by zero. A divisor with no known fact is rejected too, with one error and not two. |
| `7 / -2`, `7 % -2` | The backend alone accepts these and gives `-3` and `1`. Only the added `assert d1 > 0` rejects them. A divisor known to be nonzero but not positive is rejected the same way. |
| `0 * -3`, `-2 * 3`, `-2 * -3`, `2 * -3` | Confirmed `0`, `-6`, `6`, `-6` |
| `min(-1, 0)`, `max(-1, 0)`, `min(4, 4)` | Confirmed `-1`, `0`, `4` |
| `a == (a / b) * b + a % b` for `b > 0` | Confirmed |

Further laws for every `a` and every `b > 0`:

- `0 <= a % b` and `a % b < b`: confirmed.
- `a % b == a - (a / b) * b`: confirmed.
- `(a / b) * b <= a`: confirmed.
- Rounding up, `q == (a + b - 1) / b`: confirmed that `q * b >= a` and `(q - 1) * b < a`.
- `a / b` is the largest `q` with `q * b <= a`: **not proved as stated**, in either the form with `q` as a parameter or with `forall q`. It fails in under a second, on 3 runs and at 60 seconds. The parameter form also fails with each of 10 seeds. The missing fact is that multiplying by a positive `b` keeps the order. With `assert (q - (a / b + 1)) * b >= 0` stated it verifies (`probes/law_largest_fact.dfy`). With the literal divisor 60 it verifies unaided.

## Products and quotients by kind

| Program | Literal operand | Two variables |
|---|---|---|
| `05_calendar_date` | `y % 4`, `y % 100`, `y % 400` | None |
| `09_parking_tariff` | `24 * self.hourly`, `(minutes + 59) / 60` | `(minutes + 59) / 60 * t.hourly`, a quotient times a field |
| `crate_split` | None outside examples | `s.layers * s.items_per_layer`, `s.crates * k.per_crate`, `s.crates * (k.per_crate + 1)`, `loadable(s) / s.crates` |
| `lift_next_stop` | None | None |
| `parcel_check_digit` | `x % 10`, `len(ds) % 2`, `3 * ds[0]` | None |

What the plain translation gives, with no lemma, hint or assumption:

- `crate_split` has only two-variable forms and proves in 0.8 seconds. It also proves with 10 solver seeds and with the upper bounds 30, 8 and 4 removed (`probes/crate_unbounded.dfy`). Two mutations are rejected, so the proof is not empty: `per_crate` one too large, and `capped` with `>=`.
- `09` proves every clause that needs the two-variable product except the two that were open before. `day_charge` clause 2 needs `q * hourly == 0` exactly when `q == 0`, and gets it.
- These two-variable facts fail or run out of time. None is needed by the five programs as written. All were found while checking the rewrite.

| Fact, for a positive variable `b` | Result | Stable |
|---|---|---|
| `q * b <= a` implies `q <= a / b` | Fails in under 1 s | Same on 3 runs and at 60 s |
| `c * q <= p < c * (q + 1)` implies `q == p / c` | Fails in about 1 s. Proves when `c <= 4`. | Same on 3 runs and at 60 s |
| `(a - b) % b == a % b` | Fails | Same on 3 runs and at 60 s |
| `(a - b) / b == a / b - 1` | Times out at 20 s and at 60 s. Proves when `b <= 4`. | Same on 3 runs |
| `rem(a, b) == a % b` and `share(i, c) == i / c` by induction (`probes/equiv_general.dfy`) | 4 time outs at 20 s, about 81 s a run. At 60 s, 3 time outs and 1 plain failure. | The counts are stable at 20 s. Which lemma times out and which fails changed with the limit. Never proved. |
| `cap + rest <= (m + 59) / 60 * h` from `rest <= (m - 1440 + 59) / 60 * h` and `cap <= 24 * h` (`probes/park_step.dfy`) | Fails in under 1 s. Proves once `(m - 1440 + 59) / 60 == (m + 59) / 60 - 24` is stated, a fact the backend proves alone. Inside `charge` that fact is not enough (`park_after_plus_clause_and_fact.dfy`, 2 errors, 4.4 s). There the fact about `uncapped` quoted above is needed. | Same on 3 runs and at 60 s |

With a literal divisor the same facts verify at once. Products alone were unproblematic: `times(n, k) == n * k` proves by automatic induction, and so do the zero product and monotonic facts in `park_step.dfy`. Every failure involves a variable divisor or a quotient multiplied by a variable.

## The companion for `lift_next_stop`

`proofs/nearest.dfy` names six generated functions in `function` directives: `f_nearest`, `f_any_ahead`, `f_no_closer`, `f_closer`, `f_ahead` and `f_strictly`. It does not name `f_least` or `f_most`. Removing `least` and `most` changes the body of `closer` and no signature, so the companion applies byte for byte and does not go stale. The translation with the unchanged companion gives 18 verified, 0 errors. The 2 fewer are the two removed functions.

The lemma `NearestStep` reads `f_closer` to show that the chosen floor does not pass the nearest call of the tail. Before, the backend had to unfold `closer` and then `least` or `most`. Now it unfolds `closer` once.

`min` and `max` return `Int`. `closer` returns `Floor`, so the narrowing that the return types of `least` and `most` carried is now one obligation on `closer`. It verifies.

## Step budget

Both reports of X1 are confirmed. The messages go to stderr and the exit code is 3.

```
$ target/release/rulebound run examples/unfamiliar/05_calendar_date.rule 'Date { year = 9999, month = 1, day = 1 }'
examples/unfamiliar/05_calendar_date.rule:7:1: execution limit: step budget of 100000 exhausted in rem

$ target/release/rulebound run examples/unfamiliar/09_parking_tariff.rule 'Tariff { grace = 15, hourly = 300, cap = 2000 }' 50000
examples/unfamiliar/09_parking_tariff.rule:9:1: execution limit: step budget of 100000 exhausted in times
```

Year 6000 returns `Date { year = 6000, month = 1, day = 2 }` and 20000 minutes return `28000`, both with exit 0. The parking stay runs out in `times`, not in `started_hours`.

## Problems with the proposal

1. **It does not close a single proof.** The record says the helpers cost proofs because each is an unknown recursive function to the backend. In these five programs that is not why anything is open. The 4 open clauses are open before and after, for reasons of induction and unfolding. The record should claim fewer helpers, fewer lines and no step budget problem, and should not suggest that proof status improves.
2. **The record defines `/` by a law the backend cannot prove.** "`a / b` is the largest integer `q` with `q * b <= a`" fails for a variable `b`. The identity and the range do verify. Define `/` by those and state the "largest" reading as a consequence.
3. **The hazard is in division by a variable, not in products.** The record warns about products of two variables. Every product fact tried went through. Every failure has a variable divisor or a quotient times a variable. One of them times out even at 60 seconds. The hazard text should say so.
4. **`crate_split` was not at risk.** The record says it proves today because its helpers promise only what the proof needs. It proves just as fast with the operators, without its bounds and with 10 seeds.
5. **"The way `xs[i]` requires an index in range" does not describe the translation.** The tool emits no assertion for `xs[i]`. It relies on the backend's own check. For division the backend's own check is only `b != 0`, and it happily computes `7 / -2 == -3`. So the `b > 0` assertion is new machinery, and it alone carries the rule for negative divisors. The record needs a decision on how these obligations are named and counted in the proof report. `parcel_check_digit` gets 9 of them, all for the literals 10 and 2. A positive literal divisor should emit none.
6. **The exact contract is one way only for the backend.** `per_crate == packed / crates` gives the two inequalities, but the inequalities do not give it back for an unbounded divisor. The record's line "`per_crate` is stated as `packed / crates`" is right and should be the recommended style: state the quotient, not its bounds.
7. **Rounding up loses its name.** `(minutes + 59) / 60 * t.hourly` is the record's own example. A reader has to recognise the idiom and has to know that `/` and `*` go left to right, since `a / 60 * h` and `a * h / 60` differ under rounding down. With no local binding an author may keep a one line `started_hours` helper just for the name. That would make the count of helpers removed 9, not 10.
8. **`not` is not mentioned.** `not` shares the level of unary minus, so `not a % 2 == 0` reads as `(not a) % 2 == 0` and is a type error. This is the known `not x in xs` trap again. The record should state it next to `-7 / 2`.
9. **The fault for a negative divisor has no message.** The table gives `division by zero` for row 7 and nothing for row 8. One message should cover both and show the divisor, the way the index message shows the index and the length.
10. **The step budget no longer bounds the work.** The budget counts expression steps. With `+` a value can at most double per step, so its length grows by one bit. With `x * x` its length doubles per step, so a short recursion builds a number that fills memory well inside 100000 steps. This is reasoning from the runtime's own description and was not run. The record says nothing overflows, which is true, and does not say what limits the size. This needs a rule, for example a charge by operand length.
11. **Restated examples test the language, not the program.** `example 0 * 5 == 0`, `35 / 3 == 11`, `2 / 3 == 0` and `70 % 10 == 0` were kept because the rules of this sketch say so. In the real change they should be deleted or belong to the tests of the operators.
12. **`min` and `max` as built-in names.** No corpus program defines `fn min` or `fn max`, so nothing breaks. The record should say whether a program may define a function with a built-in name. `min(a, b)` in the translation repeats both argument texts, so `uncapped(t, minutes)` appears twice in `day_charge`. That is harmless for the proof.
13. **Repetition stays.** `s.layers * s.items_per_layer` is still written 6 times in `crate_split`. That is the local binding item, not this one, but the line count above includes it.

## Not done

- Nothing was compiled, type checked or run in the proposed syntax. The sketches were checked by eye and by diff against the originals.
- Generated tests, witnesses and counterexample search were not run on the sketches, so "Proved" above is the backend half only.
- The run-time rows of the table (the fault messages) cannot be checked until the operators exist.
- The stability check is 3 identical runs plus one at 60 seconds, as asked. A 10 seed run was added only for `crate_split` and for the "largest `q`" law.
- No attempt was made to close `never_cheaper`, `day_of_year` or the parcel clause. Each needs an induction the language cannot state.
