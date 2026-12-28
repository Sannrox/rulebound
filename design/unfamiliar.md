# Unfamiliar programs for 0.2 (X1)

Ten programs under `examples/unfamiliar/` were written on 2026-12-20 by a fresh agent that had never seen the language. It was given the [specification](specification.md), the 7 gallery programs and a runner script, in a workspace outside the project. It did not see the implementation, the decisions, the roadmap or the [stress report](stress.md). The domains of the gallery and of the stress set were excluded by name. The tool was not changed for these programs before this report.

Sections 1 to 8 are the agent's report, unedited apart from file links and workspace paths. `./cl` is the runner script it was given, which calls `python3 -B -m rulebound`. Where a quoted diagnostic held the product name of the backend, the agent wrote `[backend]`.

The orchestrator reran `check`, `test` and `prove` on all ten programs inside the project and got the same totals: 116 examples passed, 10903 admitted calls, 88 functions and 4 of 10 proved, namely programs 1, 2, 4 and 7. The raw table is `.tmp/v02.LCxmeb/unfamiliar`.

These ten programs have now informed the 0.3 plan, so they leave the unseen set, as the [benchmark guide](../benchmarks/README.md) requires.

## 1. Results

| File | Domain | Functions | Examples | Admitted calls | Proof |
|---|---|---|---|---|---|
| [01_thermostat.rule](../examples/unfamiliar/01_thermostat.rule) | Room thermostat with hysteresis (state machine) | 6 | 10 | 1206 | Proved |
| [02_circuit_breaker.rule](../examples/unfamiliar/02_circuit_breaker.rule) | Service circuit breaker and event log replay (state machine) | 9 | 12 | 1218 | Proved |
| [03_election_tally.rule](../examples/unfamiliar/03_election_tally.rule) | Plurality election count (list algorithm, reference definition) | 14 | 12 | 1861 | Open: `bump`, ensures clause 3, line 60; `tally`, ensures clause 2, line 69; `main`, ensures clause 1, line 92 |
| [04_line_wrap.rule](../examples/unfamiliar/04_line_wrap.rule) | Greedy text line wrapping (list of lists, recursive helper) | 8 | 11 | 1358 | Proved |
| [05_calendar_date.rule](../examples/unfamiliar/05_calendar_date.rule) | Calendar date validity and next day (numeric rules) | 8 | 14 | 352 | Open: `day_of_year`, ensures clause 1, line 46 |
| [06_access_policy.rule](../examples/unfamiliar/06_access_policy.rule) | Role based access policy with deny-overrides (records and sums) | 7 | 10 | 1254 | Open: `deny_only_removes`, ensures clause 1, line 48; `order_free`, ensures clause 1, line 53 |
| [07_stack_calculator.rule](../examples/unfamiliar/07_stack_calculator.rule) | Postfix stack calculator (interpreter, reference definition) | 8 | 12 | 1077 | Proved |
| [08_config_merge.rule](../examples/unfamiliar/08_config_merge.rule) | Three-way merge of configuration profiles (sum types, parallel lists) | 11 | 10 | 1113 | Open: `walk`, ensures clause 2, line 60; `walk`, ensures clause 4, line 62; `main`, ensures clause 1, line 83 |
| [09_parking_tariff.rule](../examples/unfamiliar/09_parking_tariff.rule) | Car park tariff with grace period and daily cap (numeric rules) | 8 | 13 | 332 | Open: `main`, ensures clause 4, line 58; `never_cheaper`, ensures clause 1, line 66 |
| [10_packet_reassembly.rule](../examples/unfamiliar/10_packet_reassembly.rule) | In-order packet delivery and cumulative acknowledgement (list and record) | 9 | 12 | 1132 | Open: `all_present`, termination, line 20; `main`, reads, slices and calls are defined, line 44; `main`, ensures clause 4, line 48; and 4 more |

Totals: 116 examples passed out of 116 written, 10903 admitted calls, 4 of 10 programs proved. All ten pass `./cl check` (exit 0) and `./cl test` (exit 0). `./cl prove` exits 0 for the 4 proved programs and 3 for the other 6.

## 2. Friction items

| Id | Program | Lines | What happened | Tag | Severity | Workaround |
|---|---|---|---|---|---|---|
| A1 | 05_calendar_date | 7-16 | No remainder operator. Leap year rules need `y % 4`, `y % 100`, `y % 400`. Remainder is computed by repeated subtraction, so a call costs `a / b` steps. | arithmetic | workaround | 1 extra helper `rem`, called 3 times in `leap`. |
| A2 | 05_calendar_date | 7-12 | The exact law of `rem` (`a == q * b + result`) cannot be written: there is no multiplication and no quotient. Only the range `0 <= result < b` is stated. | arithmetic | workaround | Left as a range contract. The full law would need 2 more helpers (a quotient and a product by repeated addition). |
| A3 | 09_parking_tariff | 6, 9-15, 36 | No multiplication operator. `hours * hourly` and `24 * hourly` are computed by repeated addition. | arithmetic | workaround | 1 extra helper `times`, used at 2 call sites. |
| A4 | 09_parking_tariff | 18-24 | No division and no rounding. Started hours (`ceil(minutes / 60)`) are counted by subtracting 60 repeatedly. | arithmetic | workaround | 1 extra helper `started_hours`. |
| A5 | 09_parking_tariff | 26-30 | No built-in minimum or maximum of two integers. | arithmetic | workaround | 1 extra helper `least`. |
| C1 | 02_circuit_breaker | 61-67 | No `all` or `any` over a list, and no projection, so the built-in `ordered` cannot be applied to the `at` field of a list of records. | collection operation | workaround | 2 extra recursive helpers (`in_order`, `no_failure`). |
| C2 | 03_election_tally | 8-10, 20-29, 38-41 | No bounded quantifier over a list or an index range (for all c below n, there is a c below n). | collection operation | workaround | 4 extra recursive predicates (`valid`, `beats_rest`, `some_winner`, `agrees`). |
| C3 | 03_election_tally | 13-17 | `multiset` can only be compared for equality. There is no way to read the count of one element. | collection operation | workaround | 1 extra helper `count`. |
| C4 | 03_election_tally | 43-47 | No way to build a list of n equal elements. | collection operation | workaround | 1 extra helper `zeros`. |
| C5 | 03_election_tally | 49-63 | No prefix slice `xs[:i]` and no point update. Incrementing position i cannot be written as prefix + [new] + suffix, and "the prefix is unchanged" cannot be stated with a slice. | collection operation | workaround | 2 extra helpers (`bump` recursive, `same_prefix` for the contract). The suffix half of the contract uses `xs[i + 1:]` directly. |
| C6 | 04_line_wrap | 15-25 | No `all` over a list and no concatenation of a list of lists. | collection operation | workaround | 3 extra recursive helpers (`each_fits`, `flatten`, `all_fit`). |
| C7 | 06_access_policy | 23-25 | No `any` with a predicate over a list of records. | collection operation | workaround | 1 extra helper `any_match`. |
| C8 | 08_config_merge | 32-47 | No zip of parallel lists and no quantifier over an index range. The same length equality between three lists is restated in 5 `requires` clauses. | collection operation | workaround | 3 extra recursive predicates (`clashes_exact`, `merged_exact`, `within`), 5 repeated clauses. |
| C9 | 10_packet_reassembly | 7-32 | No built-in distinctness, `all`, or subset test for lists. | collection operation | workaround | 5 extra recursive predicates (`unique`, `all_above`, `all_present`, `kept`, `subset`). |
| C10 | 10_packet_reassembly | 35-40 | No removal of an element and no filter. | collection operation | workaround | 1 extra helper `remove`. |
| P1 | 01_thermostat | 34-51 | A `match` row cannot carry a guard and there is no conditional expression. Every mode whose outcome depends on a comparison needs its own `when` function. | pattern matching | workaround | 2 extra helpers (`from_idle`, `keep_or_stop`). |
| P2 | 02_circuit_breaker | 36-38, 53-54 | Same rule: two rows of the transition table depend on a comparison. The gallery style `pick(ok, a, b)` helper builds both arms before choosing. | pattern matching | workaround | 1 extra helper `pick`, used in 2 rows. |
| P3 | 02_circuit_breaker | 17-34 | No variant test or payload projection inside an expression. `b == Open(_)` is a parse error, so "is it open", "its failure count" and "would it admit" each need a full `match` function. | pattern matching | workaround | 3 extra helpers (`is_open`, `failures`, `admits`). |
| P4 | 05_calendar_date | 18-26 | No literal patterns for integers. The month length table is written as 4 guards holding 13 `m == k` tests. | pattern matching | minor | Guards with chained `or`. |
| P5 | 07_stack_calculator | 48-59 | No variant test in an expression, so contracts about the outcome need `match` functions. | pattern matching | workaround | 2 extra helpers (`is_value`, `located`). |
| P6 | 07_stack_calculator | 31-35, 61-67 | A payload can be read only by a `match` body, and a `match` cannot sit inside a `when` row. The evaluator cannot test the token and the stack depth in one row, so the depth test is routed through `takes` and a `requires` on `apply`. | pattern matching | workaround | `takes(tokens[0])` is written 5 times. The token is matched in 3 separate functions. |
| P7 | 08_config_merge | 20-29 | No variant test or projection in an expression. | pattern matching | workaround | 2 extra helpers (`is_conflict`, `settled`). |
| P8 | 08_config_merge | 64-75 | A `match` cannot appear inside a `when` row, so the recursive walk hands each merge outcome to a separate function. | pattern matching | workaround | 1 extra helper `step`. |
| O1 | 01_thermostat | 41-43 | No `otherwise` row. The complement of two guards is written by hand. | other | minor | `rested(...)` appears 3 times and the two temperature tests 4 times in one function. |
| O2 | 01_thermostat | 53-62 | No named constant. The same record literal is repeated in every example. An experiment showed that a function with no parameters is accepted, which the specification does not mention. | other | minor | Literal repeated 10 times. |
| O3 | 02_circuit_breaker | 11-15, 42-43, 71-73 | A refinement cannot mention another value. "The failure count is below the configured threshold" cannot be part of the `Breaker` type. | other | workaround | 1 extra predicate `well_formed`, threaded through 2 `requires` and 2 `ensures` clauses. |
| O4 | 02_circuit_breaker | 79-89 | No named constant, as in O2. | other | minor | Literal repeated 10 times. |
| O5 | 03_election_tally | 74-87 | No local binding. A helper exists only to give the tally a name so it is not computed twice. | other | workaround | 1 extra helper `from_counts`. `counts[i]` is written 4 times in `lead`. |
| O6 | 04_line_wrap | 31 | The proof does not use the refinement of a list element. `lines[1][0]` was reported as "index out of range" although `Line` is declared nonempty. | other | minor | 1 redundant test `len(lines[1]) > 0`. |
| O7 | 04_line_wrap | 53-58 | No way to state a lemma. The proof needed "appending a word adds 1 + its length to the width". With plain `current + [x]` the call precondition stayed open. | other | workaround | 1 extra recursive helper `push` that carries the fact as an `ensures`. |
| O8 | 04_line_wrap | 50-51 | No local binding and no `otherwise` row. | other | minor | `width(current) + 1 + words[0]` written 2 times. |
| O9 | 05_calendar_date | 55-57 | No local binding. | other | minor | `days_in(d.month, d.year)` written 3 times in `main`. |
| O10 | 06_access_policy | 12-17 | Variants have no order. `<` on a sum type is a type error, so seniority of roles needs a mapping to integers. | other | minor | 1 extra helper `rank`. |
| O11 | 06_access_policy | 44-55 | No form for a property that relates two calls (adding a deny rule never grants, rule order is irrelevant). | other | workaround | 2 extra Bool functions with `ensures result`. |
| O12 | 06_access_policy | 28-30, 35-37 | No local binding inside contracts. | other | minor | `any_match(rules, req, Deny)` written 6 times and the `Allow` form 4 times. |
| O13 | 08_config_merge | 7 | No tuples. Returning two lists from one pass needs a named record. | other | minor | 1 extra record type `Acc`. |
| O14 | 08_config_merge | 36, 43, 64 | No local binding. | other | minor | `merge3(base[i], ours[i], theirs[i])` written 3 times. |
| O15 | 09_parking_tariff | 62-67 | No form for a property that relates two calls (a longer stay never costs less). | other | workaround | 1 extra Bool function `never_cheaper` with `ensures result`. |
| O16 | 09_parking_tariff | 69-81 | No named constant, as in O2. | other | minor | Literal repeated 11 times. |
| O17 | 10_packet_reassembly | 20-23, 55-64 | No way to supply a termination measure. `drain` terminates because the held list shrinks while `next` grows, and `all_present` because `hi - lo` shrinks. Neither argument can be written down. | other | blocked | None. Both stay unresolved. |
| O18 | 10_packet_reassembly | 35-40 | A guarantee cannot quantify over a value that is not a parameter. "`remove` keeps every lower bound of the list" cannot be stated, so the precondition of the recursive `drain` call cannot be derived from a contract. | other | blocked | None. The precondition is checked at run time only. |
| O19 | 10_packet_reassembly | 47-52 | No local binding inside contracts. | other | minor | `w.held + [seq]` written 5 times. |

## 3. Counts

Total friction items: 42.

| Tag | Items | Programs affected | blocked | workaround | minor |
|---|---|---|---|---|---|
| arithmetic | 5 | 2 (05, 09) | 0 | 5 | 0 |
| collection operation | 10 | 6 (02, 03, 04, 06, 08, 10) | 0 | 10 | 0 |
| pattern matching | 8 | 5 (01, 02, 05, 07, 08) | 0 | 7 | 1 |
| other | 19 | 9 (01, 02, 03, 04, 05, 06, 08, 09, 10) | 2 | 5 | 12 |

| Severity | Items |
|---|---|
| blocked | 2 |
| workaround | 27 |
| minor | 13 |

Items per program: 01_thermostat 3, 02_circuit_breaker 5, 03_election_tally 5, 04_line_wrap 4, 05_calendar_date 4, 06_access_policy 4, 07_stack_calculator 2, 08_config_merge 5, 09_parking_tariff 5, 10_packet_reassembly 5.

## 4. Ranked friction

Across the ten programs 45 of the 88 functions exist only because of a friction item (counted from the Workaround column).

1. **No quantifiers or higher-order list operations (C1 to C10).** 23 extra recursive helpers in 6 programs, almost all of the shape "for every element" or "for some element". A bounded `all` and `any` over a list or an index range, usable in contracts and bodies, would have removed most of them and would also give the backend one known shape to reason about instead of a new recursive predicate each time.
2. **`match` is a whole body, rows have no guards, and expressions cannot test a variant (P1 to P8).** 11 extra helpers in 4 programs plus one expression written 5 times. Allowing a guard on a match row (`Closed(n) when n + 1 < limit => ...`) and a variant test in expressions (`b is Open`) would have removed them. A conditional expression would remove the `pick` helper that the gallery itself needs.
3. **No way to state a lemma, a relational property or a termination measure (O7, O11, O15, O17, O18).** This is the main reason 6 proofs are open. It cost 4 extra functions and left 2 items blocked. A `decreases` clause and a `lemma` declaration (a proved Boolean fact that callers can cite) would have removed all five items. The diagnostics already tell the author to supply a decreases clause that the language does not have.
4. **No multiplication, division, remainder, minimum or maximum (A1 to A5).** 4 extra helpers in 2 programs. The cost is not only the helpers: a date in year 9999 and a parking stay of 50000 minutes both exhaust the step budget of 100000, and every contract that touches the helpers stays open because the backend sees a recursive function, not arithmetic. Built-in `*`, `/`, `%` on integers would have removed all five items.
5. **No local binding and no `otherwise` row (O1, O5, O8, O9, O12, O14, O19).** 7 items in 7 programs, each a repeated expression of up to 6 copies, and one helper that exists only to name a value. A `let name = expr` clause before the rows, visible in guards, results and `ensures`, would have removed them.
6. **Only suffix slicing (C5).** One program, 2 helpers. A prefix slice `xs[:i]` would turn the point update into one expression and its contract into two slice equalities.
7. **Refinements cannot depend on other values, and element refinements do not reach the proof (O3, O6).** A parameterised refinement (`Breaker(cfg)`) would remove the threaded `well_formed` predicate. Passing element refinements to the backend would remove the redundant length test.
8. **No named constants (O2, O4, O16).** 3 programs repeat one record literal 10 or 11 times in their examples. Documenting that a function with no parameters is the intended constant form would be enough.

## 5. Limitations

Things I wanted to express and could not:

- A termination argument. `drain` in program 10 and `all_present` in the same program terminate for reasons the checker does not find, and there is no place to write the measure. A lexicographic measure (a scratch version of line wrapping that flushes the current line without consuming a word) fails the same way.
- A guarantee over a value that is not a parameter, for example "removing an element keeps every lower bound of the list" or "the result of `walk` is within any wider range". Contracts can only mention parameters and `result`.
- A property of two or more calls as a contract of the function it is about. Monotonic pricing (program 9), insensitivity to rule order and safety of adding deny rules (program 6) are written as separate Boolean functions with `ensures result`. They are tested, but they read as ordinary helpers and nothing ties them to `main`.
- A property of a whole run of a state machine as a contract of the step function. For the thermostat I wanted "the plant never restarts within the dwell time over any sequence of readings". Only the one-step form is stated. The circuit breaker states its trace property only because `main` was written as a replay over an event list.
- The exact law of remainder and of rounding-up division. Without multiplication only ranges are stated (`0 <= result < b`).
- A refinement that depends on configuration, such as a failure count below the configured threshold.
- Generic helpers. `unique`, `within`, `subset` and similar predicates must be rewritten for every element type and in every program, since there are no type parameters and no imports.
- Text. There are no strings or characters, so line wrapping works on word lengths rather than words.
- Keyed data. There are no maps, so the tally is indexed by candidate number and the configuration profile by position.

Program ideas abandoned at planning time, and why:

- Progressive income tax and loan repayment schedules: both need multiplication, division and rounding in every rule, and after confirming that `*`, `/` and `%` are parse errors the programs would have been mostly arithmetic helpers. The parking tariff was kept as the numeric example because repeated addition is still tolerable there, and its cost is recorded in A3 to A5.
- An expression tree evaluator and simplifier: the specification forbids recursive type declarations, so a tree cannot be declared. The postfix calculator (program 7) replaced it.
- A tokenizer or path router: no strings.
- A build dependency ordering: too close to the excluded graph reachability domain.
- A version of the tally that reports the full ranking: it needs sorting by a key, which is an excluded domain and has no built-in support beyond `ordered` on integers.

## 6. Specification ambiguities

Each entry is a question the specification did not answer, followed by what a small experiment showed.

1. **Are there arithmetic operators beyond `+` and `-`?** No. `a * b`, `a / b` and `a % b` each fail with `parse syntax: unexpected character`. `min` and `sum` are unknown functions.
2. **Is there a local binding or a conditional expression?** No. `let x = ... in ...` and `if ... then ... else ...` both fail with `parse syntax: a clause starts on its own line`.
3. **Are prefix or two-sided slices allowed?** No. `xs[:2]` and `xs[0:2]` are parse errors. Only `xs[i:]` exists.
4. **Can a pattern be a literal?** No. `0`, `true` and `false` as patterns fail with `expected a pattern`.
5. **Can a match row have a guard, and can `match` be used inside a `when` row?** No to both. `X(n) when n > 0 => ...` fails with `expected '=>', found 'when'` and a nested `match` fails with `expected an expression, found 'match'`.
6. **Can a variant be tested without binding its payload, as in `s == A(_)`?** No. `_` is not an expression. Equality with a fully built value (`s == A(1)`, `s == B`) works.
7. **Can `with` replace two fields at once?** No. `p with a = 1, b = 2` is a parse error. `(p with a = 1) with b = 2` works.
8. **Can a record type be refined?** Yes, but only through a second declaration: `type Range = Pair where self.lo <= self.hi`. Writing `where` after a record body is a parse error.
9. **Can a refinement call helper functions, refine a list, and refer forward?** Yes to all three. `type Day = Date where valid(self)`, `type Line = List<Word> where len(self) > 0` and a refinement that calls a function declared later are accepted.
10. **Which element types do `in`, `multiset`, `==` and `ordered` accept?** `in`, `multiset` and `==` work on lists of records, sums and lists. `ordered` accepts only integer lists (`expected List<Int>, found List<Bool>`), including lists of a refined integer. A `List<Word>` can be compared with a `List<Int>`.
11. **Do variants have an order?** No. `s < t` on a sum type fails with `expected Int, found S`.
12. **Where does an empty list get its type?** From a parameter, a return type or the other side of `==`. `example [] == []` fails with `cannot infer the element type of an empty list`.
13. **Are functions without parameters allowed?** Yes. `fn limit() -> Int` is accepted and can serve as a named constant.
14. **Are generic functions allowed?** No. `fn first<T>(...)` is a parse error.
15. **Can a call result be indexed or selected from?** Yes. `mk(n)[0]`, `rec(n).a` and `[n][0]` are accepted.
16. **May a pattern variable reuse the name of a parameter?** Yes, silently. The specification only says bindings are unique within a row. In `A(n) => n` with a parameter `n`, the payload wins.
17. **Are comments allowed at the end of a code line?** Yes.
18. **May a function appear in its own contract?** No. `ensures result == count(xs, x)` on `count` fails with `check cycle: count depends on itself through types or contracts`.
19. **May two sum types share a constructor name?** No. `duplicate or ambiguous constructor X`. Constructor names are global to the program, which matters when two types both want a `Value` or `None` case.
20. **Which command reports gaps, overlaps and unsafe reads?** `check` does not. A program with overlapping guards, one with a gap, one whose sibling guard reads `xs[0]` unprotected, and one that passes an `Int` where a refined type is expected all pass `check`. `test` reports each with a concrete input. The specification says such programs are rejected but not at which stage.
21. **Which termination measures does the checker propose?** A parameter that decreases toward 0 under `requires x >= 0`, a shrinking list suffix (including steps of 2), an index rising to `len(xs)`, and repeated subtraction of a positive parameter are all proved. A lower bound rising to an upper bound parameter is not. An upper bound falling to a lower bound parameter is proved only with the extra precondition `0 <= lo`. A lexicographic measure is not found. Only `prove` checks termination. `check` and `test` accept all of these programs.
22. **Does the proof see refinements of list elements?** Not in the case I hit. With `lines: List<Line>` and `Line` declared nonempty, reading `lines[1][0]` is reported as `index out of range` until an explicit `len(lines[1]) > 0` is added. Refinements of parameters and record fields are used by the proof (program 1 relies on a positive deadband to show two guards never both hit).
23. **Is narrowing checked when a refined record is copied with `with` or built from a literal?** Yes. Returning `d with day = d.day + 1` as a `Day` is checked at run time and was proved.
24. **What integer values do generated tests use?** Small values plus the integer literals that occur in the program. A function guarded by `a > 1000` was tested at 1500 because 1500 appears in its body. Functions over small domains get fewer than 250 candidates (3 for a three-variant enum, 10 for one constrained integer).
25. **Where does `--json` go?** After the file name. `./cl prove --json FILE` and `./cl --json prove FILE` both end in a usage error.
26. **What is the execution limit?** A step budget of 100000. It is reported as `execution limit: step budget of 100000 exhausted in <function>` with exit code 3.

## 7. Tool findings

### Diagnostics that were unclear or misleading

- One open obligation marks every obligation of the program as unresolved. For program 3 `prove` printed 114 unresolved lines, of which 3 name a real problem. The other 111 all read like this one: "unresolved: valid termination (line 8): `fn valid(ballots: List<Int>, n: Int) -> Bool`: the generated program did not verify as a whole (exit code 4, 8 errors reported). [backend] program verifier finished with 12 verified, 8 errors". The same pattern gave 67, 58, 92, 72 and 77 unresolved lines for programs 5, 6, 8, 9 and 10, with 1, 2, 3, 2 and 7 specific ones. I had to filter the output to find the lines that matter. Obligations that are not implicated should keep their own verdict.
- The count of backend errors does not match the obligations named. Program 3 reports "8 errors" and names 3 obligations. Program 10 reports "11 errors" and names 7.
- "cannot prove termination; try supplying a decreases clause; decreases expression at index 0 must be bounded below by 0" (program 10, `drain`, line 55) and "decreases expression must be bounded below by 0" (`all_present`, line 20). The language has no decreases clause, the author never sees the expression that was tried, and "index 0" refers to something outside the source.
- "index out of range" for `greedy` in the first version of program 4. The message does not say which read, and the read is safe by the declared type of the elements.
- "parse syntax: a clause starts on its own line" for `let`, for `if` and for `p with a = 1, b = 2`. The message describes layout while the real cause is an unsupported form.
- Diagnostics leak the product name and process exit code of the backend, which a program author cannot act on.
- "a postcondition could not be proved on this return path" does not say which return path (which row) for functions with several rows.
- The usage text printed on a misplaced `--json` lists a fifth command, `emit`, that the runner description does not mention. I did not use it.
- Clear diagnostics, for balance: run-time contract failures are specific. Example: "run post: main(Tariff { grace = 0, hourly = 1, cap = 100 }, 1441): ensures clause 4 failed for result 101: `result <= uncapped(t, minutes)` with uncapped(t, minutes) = 25". Gap and overlap reports name the rows and the input.

### Generated inputs that admitted few calls

| Program | Function | Tried | Admitted |
|---|---|---|---|
| 05_calendar_date | `day_of_year` | 30 | 1 |
| 05_calendar_date | `main` | 30 | 1 |
| 08_config_merge | `clashes_exact` | 250 | 11 |
| 08_config_merge | `merged_exact` | 250 | 3 |
| 08_config_merge | `sound` | 250 | 16 |
| 08_config_merge | `walk` | 250 | 7 |
| 08_config_merge | `main` | 250 | 16 |
| 09_parking_tariff | `uncapped` | 250 | 29 |
| 09_parking_tariff | `day_charge` | 250 | 29 |
| 09_parking_tariff | `charge` | 250 | 29 |
| 09_parking_tariff | `main` | 250 | 29 |
| 09_parking_tariff | `never_cheaper` | 250 | 6 |
| 10_packet_reassembly | `remove` | 250 | 45 |
| 10_packet_reassembly | `drain` | 250 | 36 |

No function admitted zero calls. The causes are visible in the table: a refined record whose predicate is a calendar rule (program 5, where `main` was exercised by a single generated date), three parallel lists that must have equal length (program 8), a record refinement with five conjuncts (program 9) and a membership precondition (program 10).

Functions that received very few candidates because their input space is small: `zeros` in 03_election_tally (9), `leap` in 05_calendar_date (10), `year_length` in 05_calendar_date (10), `rank` in 06_access_policy (3), `takes` in 07_stack_calculator (15), `gives` in 07_stack_calculator (15), `started_hours` in 09_parking_tariff (10).

A fault that generated tests missed: the first draft of program 9 did not bound the cap by the price of 24 hours. `./cl test` passed with 29 admitted calls of `main`. `./cl run` with hourly 1, cap 100 and 1441 minutes then failed ensures clause 4 with result 101 against an uncapped price of 25. `./cl prove` had left that clause unresolved, which is what made me look. I fixed the refinement of `Fair`; the clause is true now and still unproved.

Step budget: `./cl run` on program 5 succeeds for year 6000 and exhausts the budget of 100000 steps for year 9999. On program 9 a stay of 20000 minutes succeeds and a stay of 50000 minutes exhausts the budget. Both are consequences of arithmetic by repeated subtraction and addition.

### Proofs left unresolved, with my reading

- **03_election_tally.** `bump` clause 3 (line 60): `same_prefix` counts an index down while `bump` recurses on the tail, so the backend would need a fact relating the predicate on a list to the predicate on its tail. `tally` clause 2 (line 69): needs "bumping position c raises `count` for c by one and leaves other counts alone", an induction that cannot be stated. `main` clause 1 (line 92): `lead` carries no contract. Its invariant ("best is the maximum of the tallies seen so far and `shared` says whether it is unique") would need about three more quantifier helpers. All three clauses are checked on every admitted call.
- **05_calendar_date.** `day_of_year` clause 1 (line 46): the upper bound needs the twelve month lengths summed, which means unfolding `days_before` eleven times with a leap year case split. No other obligation of the program is named, including the three guarantees of `main`.
- **06_access_policy.** `deny_only_removes` (line 48) and `order_free` (line 53): both need induction over list concatenation for `any_match`. The contracts of `main` and `decide` are not implicated.
- **08_config_merge.** `walk` clause 2 (line 60) needs "within a range implies within a wider range". Clause 4 (line 62) needs "an index below every element is not a member". `main` clause 1 (line 83) follows from those plus a fact about `merged` that `walk` does not state, because `merged_exact` speaks about the full list and `walk` builds a suffix.
- **09_parking_tariff.** `main` clause 4 (line 58) needs that `times` is monotonic and distributes over addition, and that `started_hours` grows by 24 per day. `never_cheaper` (line 66) is an induction over two stays. To the backend `times` is an opaque recursive function.
- **10_packet_reassembly.** Two termination obligations (lines 20 and 55) for which no measure can be supplied. The recursive call of `drain` needs `unique` and `all_above` to survive `remove`, which cannot be stated generally (O18). A scratch version with a stronger contract on `remove` left the same 7 obligations open and added 3 more. The guarantees of `main` (lines 48 to 50) depend on `drain`.
- The four proved programs (1, 2, 4, 7) are the two state machines, the interpreter, and line wrapping after the `push` helper was added. The pattern is that single-step case analysis proves without help, and anything that needs a fact about a recursive predicate does not unless the fact can be attached to a recursive function of the same shape.

## 8. Inputs given

Files read:

- `specification.md`
- `gallery/graph.rule`
- `gallery/payment.rule`
- `gallery/search.rule`
- `gallery/seat.rule`
- `gallery/sort.rule`
- `gallery/transfer.rule`
- `gallery/withdrawal.rule`

The runner `cl` was executed but not opened, and its target was not read. The links inside the specification (`programs.md`, `shared-contracts.md`, `scope.md`) were not followed. Nothing outside the workspace was read and the web was not used. Besides the ten programs I wrote experiment files under `scratch/` and read back only my own files and the output of the runner.
