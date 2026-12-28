# Survey of open obligations (V1)

Done on 2026-12-21 for task V1 of the [0.4 plan](../../../roadmap/0.4-verification.md). Nothing in the crate, the examples or the companions was changed. The files here are evidence and no tool reads them.

**Every open obligation closes by hand: the 11 of the comparison copies and the 20 of the originals.** No addition assumes anything. No obligation was found false.

## How to read the files

- `<group>.<program>.<function>.<obligation>.dfy` holds the emitted source plus the additions for one obligation. Each addition follows a line `// added: class N, <rule or fact name>`.
- A program with several open obligations also has `<group>.<program>.all.dfy` with every addition. That file verifies with no error. A file for one obligation of such a program still reports the other obligations.
- `companions/` holds the three programs that have a small companion, with the companion removed and the rule `quantified form` in its place.
- `proving/` holds two programs that already prove, with the same rule applied.
- `today/` holds copies written in the contract language that close an obligation with no change to the tool.
- `additions.py` regenerates and checks all of it: `python3 -B decisions/sketches/verification/additions.py` at the project root. It runs the backend on copies in a fresh temporary directory, with a time limit of 20 seconds and one core. One run takes about 85 seconds.

Two attributes of the backend are used. Neither assumes a fact. `{:induction false}` switches off the backend's own guess of an induction in one lemma. `{:fuel f, 12}` sets how often a function is unfolded in one assertion, and is used only in the alternative file for program 05.

## Classes

1. Shape. The translation could propose the addition from the shape of the program.
2. Stated fact. A person states a fact in the contract language. The backend finds the proof alone or with a class 1 rule.
3. Stated measure.
4. Proof steps. A hand written proof body.
5. Not closed.

An obligation gets the highest class among the additions it needs.

## Counts

| Class | Copies (11) | Originals (20) |
|---|---|---|
| 1 Shape | 2 | 11 |
| 2 Stated fact | 7 | 6 |
| 3 Stated measure | 0 | 0 |
| 4 Proof steps | 2 | 3 |
| 5 Not closed | 0 | 0 |

Two measure rules fire on one function each. Under the reading that a rule for one obligation is no rule, they move to class 3: the copies become 1, 7, 1, 2, 0 and the originals 9, 6, 2, 3, 0.

## Obligations of the copies

Seconds are for the file of the obligation. The emitted source alone takes 0.8 to 1.1 seconds.

| Program | Obligation | Class | Addition | Lines | Seconds |
|---|---|---|---|---|---|
| 03_election_tally | `tally` ensures 2 | 2 | Fact `zeros_are_zero`, used in `tally` at the call of `zeros`. Empty proof body. | 6 | 1.0 |
| 03_election_tally | `main` ensures 1 | 2 | Fact `lead_keeps_top` with the helper test `top`, used in `main`. Empty proof body with the measure of `lead`. | 15 | 1.0 |
| 05_calendar_date | `day_of_year` ensures 1 | 2 | Facts `days_grow` and `days_fill_year`, used in `day_of_year`. Empty proof bodies. Alternative: one assertion that unfolds `days_before` 12 times, 1 line. | 12 | 0.9 |
| 08_config_merge | `main` ensures 1 | 2 | Fact `walk_settles`, used in `main` at the call of `walk`. Empty proof body with the measure of `walk`. | 9 | 1.1 |
| 09_parking_tariff | `main` ensures 4 | 4 | Fact `charge_below`, used in `main`. Body: the induction step and one arithmetic line by hand. | 12 | 0.8 |
| 09_parking_tariff | `never_cheaper` ensures 1 | 2 | Fact `charge_grows`, used in `never_cheaper`. Empty proof body. | 7 | 0.8 |
| 10_packet_reassembly | `drain` termination | 1 | Measure `len(held)`, rule `length through a call`. | 1 | 1.2 |
| 10_packet_reassembly | `drain` recursive call, requires 1 and 2 | 2 | Three facts about `remove`, used in `drain`. Empty proof body. One line gives a fact for every member of the list. | 10 | 1.0 |
| caret_pick | `best` ensures 1 | 1 | Rule `quantified form` for `none_allowed` and `none_newer`, used in `best`. Alternative in class 2: two facts, 25 lines. | 23 | 1.2 |
| bracket_scan | `main` ensures 3 | 4 | Six lemmas, a helper function and a helper test relate the stack of the scanner to the rewriting oracle. | 101 | 1.4 |
| parcel_check_digit | `main` ensures 2 | 2 | Fact `full_splits`, used in `main`. Body: the induction step, with the backend's induction guess off. | 9 | 1.0 |

## Obligations of the originals

| Program | Obligation | Class | Addition | Lines | Seconds |
|---|---|---|---|---|---|
| bracket_scan | `main` ensures 3 | 4 | The proof of the copy, unchanged. | 101 | 1.4 |
| parcel_check_digit | `main` ensures 2 | 2 | Facts `mod10_is`, `odd_is` and `full_splits`. | 29 | 1.1 |
| 03_election_tally | `bump` ensures 3 | 1 | Rule `quantified form` for `same_prefix`. | 12 | 1.1 |
| 03_election_tally | `tally` ensures 2 | 2 | Rule `quantified form` for `valid`, `agrees` and `same_prefix`, plus the fact `zeros_are_zero`. | 44 | 1.3 |
| 03_election_tally | `main` ensures 1 | 2 | Rule `quantified form` for `valid`, `agrees`, `beats_rest` and `some_winner`, plus the fact `lead_keeps_top`. | 76 | 1.4 |
| 05_calendar_date | `day_of_year` ensures 1 | 2 | The two facts of the copy. | 12 | 0.9 |
| 06_access_policy | `deny_only_removes` ensures 1 | 1 | Rule `quantified form` for `any_match`. | 11 | 1.0 |
| 06_access_policy | `order_free` ensures 1 | 1 | The same. | 11 | 1.0 |
| 08_config_merge | `walk` ensures 2 | 1 | Rule `quantified form` for `within`. | 11 | 1.2 |
| 08_config_merge | `walk` ensures 4 | 1 | Rule `quantified form` for `clashes_exact`. | 12 | 1.2 |
| 08_config_merge | `main` ensures 1 | 2 | Rule `quantified form` for `within`, `clashes_exact` and `merged_exact`, plus the fact `walk_settles`. | 42 | 1.4 |
| 09_parking_tariff | `main` ensures 4 | 4 | Facts `times_is`, `hours_are` and `charge_below`. Body: closed forms at two stays, the induction step and one arithmetic line. | 34 | 1.0 |
| 09_parking_tariff | `never_cheaper` ensures 1 | 4 | Facts `times_is`, `hours_are` and `charge_grows`. Body: closed forms at two stays and the induction step. | 30 | 2.9 |
| 10_packet_reassembly | `all_present` termination | 1 | Measure `hi - lo`, rule `countdown to a bound`. It replaces the proposed measure `hi`, so it is a change and not an addition. | 1 | 1.0 |
| 10_packet_reassembly | `drain` termination | 1 | Measure `len(held)`, rule `length through a call`. | 1 | 1.1 |
| 10_packet_reassembly | `drain` recursive call, requires 1 and 2 | 2 | Rule `quantified form` for five tests, plus the three facts about `remove`. | 63 | 1.5 |
| 10_packet_reassembly | `main` call of `drain`, requires 1 and 2 | 1 | Rule `quantified form` for `unique` and `all_above`. | 21 | 1.5 |
| 10_packet_reassembly | `main` ensures 4 | 1 | Rule `quantified form` for `all_above`. | 11 | 1.1 |
| 10_packet_reassembly | `main` ensures 5 | 1 | Rule `quantified form` for `kept`. | 11 | 1.1 |
| 10_packet_reassembly | `main` ensures 6 | 1 | Rule `quantified form` for `subset`. | 11 | 1.1 |

The whole files take 1.5 seconds for 03, 1.4 for 08, 3.0 for 09 and 2.3 for 10.

## Class 1 rules

| Rule | Obligations it closes | Also tried on | Result |
|---|---|---|---|
| **Quantified form.** A recursive test whose recursive row joins a test of one element with its own call by `and` or `or`, walking a list by its tail or an index to a bound, gets a lemma: the test equals `all` or `any` of the element test over the positions walked. The lemma has the requires and the measure of the test and an empty body. | Copies: `caret_pick` `best`. Originals: 03 `bump`, 06 both, 08 `walk` 2 and 4, 10 `main` call and ensures 4 to 6. It also serves five class 2 obligations of the originals. | `caret_pick`, `lift_next_stop` (original and copy) and `shift_rest` with their companions removed. 02_circuit_breaker and 04_line_wrap, which prove. | The three companion programs verify with no companion, each within 0.1 seconds of its time with the companion (1.2 to 1.4 seconds). 02 still verifies, 0.9 to 1.0 seconds. 04 loses one proved obligation, see below. |
| **Use for all arguments.** A proved fact is also emitted as a lemma with no parameter that states it for all arguments. A function that needs it calls that lemma once at the start of its body. | Every use of the rule above. The two facts of the alternative for `caret_pick`. `odd_is` in the original `parcel_check_digit`. | As above. | As above. In 04_line_wrap the two forms together, called in `wrap`, make the recursive call of `wrap` fail on "callers pass a valid words". Each form alone verifies. So does calling the lemma at the arguments of `wrap`. |
| **Length through a call.** A recursive call that passes `g(.., xs, ..)` for the list `xs`, where `g` ensures `len(result) == len(xs) - k` or `len(result) < len(xs)`, shortens `xs`. | `drain` termination, copy and original. | 04_line_wrap `wrap`, which passes `push(current, words[0])`. `bracket_scan` `reduces`, which passes `cancel(ts)`. | The rule does not fire on either: `push` ensures a longer list and `cancel` ensures `<=`. Both are unchanged. It fires on one function of the corpus. |
| **Countdown to a bound.** An integer parameter `p` that counts down, with `requires lo <= p`, gets the measure `p - lo`. | `all_present` termination, original only. | 05 `days_before` as `m - 1`. 09 `charge` and `graph` `exact` and `reaches` as `p - 0`. | Results unchanged: 05 and 09 keep the same open obligations and `graph` its 30 verified tasks. It fires with a bound other than 0 on one open obligation. |
| **Induction step for a stated fact.** A fact about a recursive function at its own parameters becomes a lemma with the measure of that function. Its body is empty, or one call of itself with the arguments of the recursive call. | It gives the proof for every class 2 fact above. | 15 fact lemmas in 7 programs. | 13 prove with an empty body. `full_splits` needs the step and the backend's guess switched off: the empty body times out at 20 seconds, and the step with the guess on proved once in 13 seconds and then timed out. `charge_below` needs one more line by hand. |

Details the rule `quantified form` depends on:

- The form is the translation of `all` and `any` in 0.3: over an index for `and`, over an index and over membership for `or`. With membership alone `within` in 08 does not prove. With an index alone `any_match` in 06 does not prove across `a + b`.
- When the element test calls a recursive function, the form must be a named test of its own. Written twice, the backend treats the two quantifiers as different formulas. This hit `beats_rest`, `some_winner` and `agrees` in 03.
- Two of 25 lemmas need the induction step in the body: `beats_rest` and `some_winner`. The other 23 have an empty body.
- A lemma about `f` may not be called inside `f` or a function `f` calls. The backend rejects that cycle as a termination failure.

Two more shapes fit one obligation each and are not counted as rules. A fact over every element of a list is also asserted for every member (one line in `drain`). A function whose countdown parameter is bounded by literals is unfolded that many times (the alternative for 05).

## Facts and measures in the contract language

| Fact | Program | Needed in the proof of |
|---|---|---|
| `all(i in 0..n, zeros(n)[i] == 0)` | 03 | `tally` |
| `top(counts, i, best) implies top(counts, len(counts), lead(counts, i, best))`, with `top(counts, i, l)` as `0 <= l.who and l.who < i and l.votes == counts[l.who] and all(j in 0..i, counts[j] <= l.votes) and (l.shared == any(j in 0..i, j != l.who and counts[j] == l.votes))` | 03 | `main` |
| `(1 <= m and m <= n and n <= 12) implies days_before(m, y) + days_in(m, y) <= days_before(n, y) + days_in(n, y)` | 05 | `day_of_year` |
| `days_before(12, y) + days_in(12, y) == year_length(y)` | 05 | `day_of_year` |
| `all(k in i..len(base), walk(base, ours, theirs, i).merged[k - i] == settled(merge3(base[k], ours[k], theirs[k]), base[k]))` | 08 | `main` |
| `charge(t, minutes) <= uncapped(t, minutes)` | 09 | `main` |
| `shorter <= longer implies charge(t, shorter) <= charge(t, longer)` | 09 | `never_cheaper` |
| `times(n, k) == n * k` and `started_hours(minutes) == (minutes + 59) / 60` | 09 original | the two facts above |
| `(unique(xs) and x in xs) implies unique(remove(xs, x))` | 10 | `drain` |
| `(unique(xs) and x in xs) implies all(y in remove(xs, x), y in xs and y != x)` | 10 | `drain` |
| `(unique(xs) and x in xs) implies all(y in xs, y == x or y in remove(xs, x))` | 10 | `drain` |
| `len(ds) > 0 implies full(ds) == weighted(init(ds)) + last(ds)` | parcel | `main` |
| `mod10(n) == n % 10` and `odd(n) == (n % 2 == 1)` | parcel original | `main` and `full_splits` |
| `none_allowed(req, have) implies none_newer(req, have, v)` | caret, alternative | `best` |
| `(none_newer(req, have, w) and below(w, v)) implies none_newer(req, have, v)` | caret, alternative | `best` |

Measures: `len(held)` for `drain` and `hi - lo` for `all_present`. Both come from a rule above.

## What closes today with no change to the tool

Seven of the 11 obligations of the copies close when the author writes the fact as a clause of the helper, or uses `all`. The files are in `today/`.

| Copy | Change in the contract language | Result of `prove` |
|---|---|---|
| 03_election_tally | One more `ensures` on `zeros`. The test `top`, one `requires` and one `ensures` on `lead`. | Proved. `lead` admits 11 generated calls instead of 122. |
| 05_calendar_date | Two `ensures` on `days_before` that give its value from a list of twelve numbers. | Proved. |
| 08_config_merge | One more `ensures` on `walk`. | Proved. |
| 10_packet_reassembly | Three more `ensures` on `remove`. | The recursive call is proved. Termination stays open. |
| parcel_check_digit | One more `ensures` on `full`. | Proved. |
| caret_pick | `none_allowed` and `none_newer` written with `all`. | Proved. |
| 09_parking_tariff | `ensures result <= uncapped(t, minutes)` on `charge`. | Not proved. `never_cheaper` stays open too. |

A fact needs a form of its own only when it is not about one function at its own parameters: it relates two calls (`charge_grows`), or two functions with a value neither of them returns (the alternative for `caret_pick`).

## The four companions

| Companion | Lines, directives | Content by class | With the rule `quantified form` |
|---|---|---|---|
| `best.dfy` | 83, 10 | `BelowStrict` and two list facts are class 2, 28 lines. `BestStep` is class 4, 28 lines. | Not needed. The original proves with two forms. |
| `nearest.dfy` | 67, 7 | Two list facts are class 2, 21 lines. `NearestStep` is class 4, 21 lines. | Not needed, for the original and its copy. |
| `roster.dfy` | 83, 9 | Three facts that extend a range by one are class 2, 37 lines. `FindStep` is class 4, 18 lines. | Not needed. |
| `reachability.dfy` | 281, 22 | The seven `ensures` directives are the rule itself, written by hand. `HeadTail`, `SubsetStep` and their three `call` directives prove them, 14 lines. The measure of `walk` is class 3: `len(graph) - len(seen), len(queue)`. `Pigeonhole`, the two path lemmas, `ShortenPath`, `ExtendReach`, `Closed` and `WalkStep` are class 4, 211 lines. | Not tried. The class 4 part stays. |

Three companions, 233 lines and 26 directives, are replaced by one rule. In the fourth, 10 of 22 directives are the rule.

## Findings

- **A failed termination check hides later obligations.** With the measure of `drain` in place and nothing else, three more postconditions of `drain` fail in the copy (ensures 2, 3 and 4) and two in the original. The baseline does not name them. After a failed check the backend takes the failed condition as given, and here that condition cannot hold, so everything after it on the path passes. The count of 11 is three short. An obligation that is not named is not thereby proved.
- **More facts can cost a proof.** In 04_line_wrap two quantified forms used together make a proved obligation fail. In the copy of 10 several sets of true facts about `remove` made postconditions fail that another set proved. A proposal should be tried only when a program is unresolved, and the result kept only when nothing else is lost.
- **A fact is lost when its lemma is called inside an expression.** `assert g ==> (Lemma(); true)` proves nothing for the rest of the body. The call has to stand before the selection, or the assertion has to state the fact.
- **No obligation is false.** `test --bound 2000` passed on all 16 unresolved files. The bound does not raise every count: `day_of_year` stays at 1 admitted call of 30, and `main` of `bracket_scan` at 30.

## Not done

- The rule `quantified form` was not applied to `graph`, and not to the copies that prove.
- The rules were applied by hand. No recognizer was written, so "the translation could propose it" rests on the stated rule and on these files.
- The wrong variant each proposal needs under the plan is left to I1.
