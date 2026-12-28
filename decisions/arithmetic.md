# Arithmetic (A1)

**Decided by the owner on 2026-12-20: A, B and C approved, D rejected, as recommended, with everything listed under the decision table.** Nothing is built yet. A2 builds them. The text below is the record as it was decided on.

Written 2026-12-20 as a draft for the owner. The work item is A1 in the [0.3 plan](../roadmap/0.3-expressiveness.md). Five programs were rewritten in the proposed syntax and their hand translations given to the backend. The files, the commands and the full findings are in [sketches/arithmetic](sketches/arithmetic/README.md).

## Decision asked

Approve or reject each item.

| Item | Form | Recommendation | If rejected |
|---|---|---|---|
| A | `a * b` | Approve | `times` stays in two programs and still exhausts the step budget on a long stay, and B loses its law |
| B | `a / b` and `a % b`, defined only for `b > 0`, rounding down | Approve | `rem`, `share`, `started_hours`, `mod10` and `odd` stay, and `rem` still exhausts the step budget on a late year |
| C | `min(a, b)` and `max(a, b)` | Approve | `least` and `most` stay in two programs |
| D | Division by a negative number | Reject for 0.3. B leaves both common answers open. | A negative divisor is a fault |

Approving an item also approves these, each stated in full below:

- With A or B: how the operators count against the step budget.
- With B: the wording, class and exit code of the fault for a divisor that is not positive, and where the new obligation shows in a proof report.
- With A and B: that the crate's own integers gain multiplication and division, and no dependency is added.
- With B: that `a // b` stays `a` followed by a comment, with no check for it. See Known hazards.

## Proposal

```
fn leap(y: Int) -> Bool
  requires y >= 1
  when true => y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)

fn uncapped(t: Fair, minutes: Int) -> Int
  requires minutes >= 0
  ensures result >= 0
  when true => (minutes + 59) / 60 * t.hourly
```

- `*`, `/` and `%` take two integers and bind stronger than `+` and `-`, weaker than unary minus and `not`, and associate to the left. So `-7 / 2` is `(-7) / 2`, and `a / 60 * h` is `(a / 60) * h`, which differs from `a * h / 60`.
- `a * b` is the mathematical product. Integers stay unbounded, so nothing overflows.
- **The divisor must be positive.** `a / b` and `a % b` require `b > 0`, as `xs[i]` requires an index in range. A guard or a `requires` may establish it. Otherwise it is a fault at run time and an open obligation in a proof. No value is made up for division by zero.
- **The fault.** It has the class and exit code of an index out of range today, class `bounds` and exit 1, and the same shape: ``run bounds: main(7, 0): divisor 0 is not positive at `a / b` with a = 7, b = 0``. A class of its own would be a new word in the output and is not proposed.
- **Division rounds down.** For `b > 0`, `a / b` and `a % b` are the one pair of integers with `a == (a / b) * b + a % b` and `0 <= a % b` and `a % b < b`. The remainder is never negative, also for negative `a`. It follows that `a / b` is the largest `q` with `q * b <= a`.
- Rounding up needs no operator: `(a + b - 1) / b`.
- `min(a, b)` and `max(a, b)` take two integers and join the built-in names. A program cannot define a function with either name.
- **The step budget still bounds work.** A product can double the length of a number, so a chain of squarings could fill memory within few steps. `*`, `/` and `%` therefore cost extra steps on long numbers: the length of one operand times the length of the other, where the length of a number is its count of decimal digits divided by 9 and rounded up. For numbers below one thousand million that is one step and changes nothing. No program in the corpus comes near the difference.

### Negative and zero cases

| Expression | Value | Note |
|---|---|---|
| `7 / 2`, `7 % 2` | `3`, `1` | |
| `-7 / 2`, `-7 % 2` | `-4`, `1` | Rounds down, not toward zero. The remainder is never negative. |
| `-(7 / 2)` | `-3` | Parentheses change the answer |
| `-6 / 2`, `-6 % 2` | `-3`, `0` | |
| `-1 / 2`, `-1 % 2` | `-1`, `1` | |
| `0 / 5`, `0 % 5` | `0`, `0` | |
| `7 / 0`, `7 % 0`, `0 / 0` | Fault | `divisor 0 is not positive` at run time, an open obligation in a proof |
| `7 / -2`, `7 % -2` | Fault | `divisor -2 is not positive`, see D |
| `0 * -3`, `-2 * 3`, `-2 * -3` | `0`, `-6`, `6` | |
| `2 * -3` | `-6` | Unary minus may follow an operator |
| `min(-1, 0)`, `max(-1, 0)`, `min(4, 4)` | `-1`, `0`, `4` | |
| `a == (a / b) * b + a % b` | True for every `a` and every `b > 0` | The law X1 could not write (A2) |

Every row was checked against the backend, with two controls that it rejects: `-7 / 2 == -3` and `-7 % 2 == -1`. The backend alone rejects a zero divisor and accepts a negative one, with the answers `-3` and `1`. Only the tool's own `b > 0` obligation turns a negative divisor into a fault.

## Evidence

X1 counted 5 arithmetic items in 2 of 10 programs and 4 helpers ([report](../design/unfamiliar.md)). Two program ideas were abandoned for lack of arithmetic.

| Source | Helpers today | With A to C |
|---|---|---|
| X1 A1, A2, program 05 | `rem` | 0. The exact law becomes writable. |
| X1 A3, program 09 | `times` | 0 |
| X1 A4, program 09 | `started_hours` | 0 |
| X1 A5, program 09 | `least` | 0 |
| `crate_split.rule`, the plan's driver | `times`, `share`, both promising inequalities only | 0 |
| `lift_next_stop.rule`, moved here from C1 | `least`, `most` | 0. `closer` stays. |
| `parcel_check_digit.rule` | `mod10`, `odd`, and weight 3 as a triple sum | 0 |

All 10 helpers go. Every divisor in these programs is a positive literal or has a positive refinement, so B's rule cost no extra guard or clause.

### What the rewrite measured

| Measure | Today | With A to C |
|---|---|---|
| Functions in the 5 programs | 41 | 31 |
| Lines of code, without comments and examples | 232 | 174 |
| Programs the backend proves | 2 | 2 |
| Open obligations | 4 | The same 4 |
| Backend time per program | About 1 s | Unchanged, and the same over 3 runs and with a limit of 60 s |

- **Arithmetic closes no proof.** The 4 open clauses are open before and after, for reasons of induction and unfolding and not for lack of operators. What the operators buy is shorter programs, exact contracts and runs that finish.
- **Runs that fail today.** `execution limit: step budget of 100000 exhausted in rem` for a date in year 9999, and `step budget of 100000 exhausted in times` for a stay of 50000 minutes. Both become a handful of steps.
- For every removed helper, the backend proved it equal to the operator that replaces it, for the divisors the programs use. So every clause of a function that remains says what it said, though the sketches cannot run. The 9 `requires` and 17 `ensures` of the removed helpers leave the text. Unlike the helper clauses lost in the [pattern matching record](pattern-matching.md), each of them is a law of the operator, which the language now guarantees by definition.
- `crate_split.rule` stays proved, though all its products and its quotient have two variable operands. It also proves with 10 different solver seeds, and two wrong variants are rejected.
- The companion of `lift_next_stop.rule` names neither `least` nor `most`, so it keeps applying unchanged.
- 5 example lines call a removed helper and were restated with the operator, such as `example 0 * 5 == 0`. They now test the language and not the program, so A2 deletes them from the comparison copies.

## Proof translation

| Form | Backend form |
|---|---|
| `a * b` | The backend's integer product |
| `a / b`, `a % b` | The backend's integer division and remainder, after an assertion that `b > 0` |
| `min(a, b)`, `max(a, b)` | `if a <= b then a else b` and its mirror |

The backend defines division by the rule that the remainder is never negative. For a positive divisor that is rounding down, so the translation is the identity and needs no encoding.

Rules the build needs:

- **The `b > 0` obligation is new.** For `xs[i]` the tool emits nothing and relies on the backend's own bounds check. The backend's own check for division is only `b != 0`, so the tool must emit `b > 0` itself, and that obligation alone carries the rule for negative divisors. In the proof report it is part of the existing line `reads, slices and calls are defined`, with the reason `divisor might not be positive`. No new line is added.
- A divisor that is a positive literal emits no obligation. `parcel_check_digit.rule` would otherwise get 9 for the literals 10 and 2.

What the backend can and cannot do, measured:

- A literal divisor or factor is cheap. Every such fact tried was proved at once.
- A product of two variables was fine in every case tried, including `times(n, k) == n * k` by induction.
- **A variable divisor is the weak spot.** For a variable `b > 0` the backend failed to prove that `q * b <= a` implies `q <= a / b`, that `(a - b) % b == a % b`, and that a helper by repeated subtraction equals `a / b`. No program in the corpus needs these. A proof that does stays unresolved, which is reported as unresolved and never as proved.
- So a contract should state a quotient directly, as in `per_crate == packed / crates`. That form proves and implies the two inequalities `crate_split.rule` promises today. The inequalities do not give the quotient back for an unbounded divisor.

## Options cut

| Option | Why cut |
|---|---|
| D, division by any nonzero number | Two answers are in use for a negative divisor. One keeps the remainder nonnegative (`7 / -2` is `-3`), the other gives the remainder the sign of the divisor (`7 / -2` is `-4`). No program in the corpus divides by a negative number. With B, every program stays valid under either answer later. |
| Rounding toward zero | The most common machine rule. It makes the remainder negative for a negative dividend, so `x % 2 == 1` no longer tests for odd, and it differs from the backend, so every division would need an encoding and proofs would get weaker. |
| Division by zero is zero | Total, and some proof tools do it. It silently changes an answer, which the specification rules out for overflow for the same reason. |
| A rounding up operator | `(a + b - 1) / b` says it. One use in the corpus. |
| A power operator | No program needs it. |
| `min` and `max` of a list | No X1 item. Would need the binder form of the [collection record](collection-operations.md). |
| Leave arithmetic out | Then what stays inexpressible is below. |

## What stays inexpressible

With A to C approved: division by a negative number, and nothing else from X1. A fact about division that the backend does not find, such as the one program 09 needs for `main` ensures clause 4, still has no place to be stated. That is the lemma request of X1 and not an arithmetic one. If the record is dropped: remainder, multiplication and division stay helpers by repeated addition, their exact laws cannot be stated, large inputs exhaust the step budget, and tax and loan programs stay out of reach.

## Known hazards

- `a // b` is `a` followed by a comment, in a language where `//` starts a comment and `/` now divides. This checks and runs today and returns `a`. A writer used to `//` as division gets a different program without an error. Contracts and examples are the net. A check for it is not proposed, since a comment after an expression is ordinary.
- A proof that needs a fact about division by a variable can stay unresolved, see Proof translation.
- Rounding up loses its name. `(minutes + 59) / 60` says less than `started_hours(minutes)`, and an author may keep a one row function for the name.
- `not a % 2 == 0` is a type error, like `not x in xs` today, since `not` binds stronger than `%`.
- The operators shorten what they replace and nothing else. `s.layers * s.items_per_layer` is still written 6 times in `crate_split.rule`.

## Complexity ledger

| Item | Payer | Kind | Decision |
|---|---|---|---|
| Arithmetic by recursion, one helper per operation per program | Author, reader, runtime, prover | Accidental | Remove with A and B |
| Three operators and one precedence level | Reader, parser | Essential | Keep |
| A rule for negative dividends | Reader | Essential | Keep, one row in the table |
| A rule for negative divisors | Reader, every stage | Uncertain | Cut, see D |
| Multiplication and long division for unbounded integers in the crate | A2 | Essential | Keep, written in the crate. Its integers have only addition and subtraction today. The crate has no dependency, and a library for two operations would be the first. |
| `min` and `max` | Reader | Accidental, 3 helpers in 2 programs | Keep as built-in names, since each program would otherwise define its own |

## Reuse decision

- **Job.** Compute products, quotients and remainders of unbounded integers, with one defined answer for every sign and a fault where there is none.
- **Verdict.** Generalize.
- **Concept.** The integer operators `+` and `-` and their precedence level. The rule that `xs[i]` requires a valid index, for the divisor. The built-in names. The backend's own integer operators.
- **Edge.** Nothing leaves the compiler. The crate's integer type gains two operations.
- **Searched.** The operator table in the specification, the integer module of the crate, the index and slice obligations in the verifier, the stress report for `times` and `share`, the deferred list of 0.1. `+` and `-` fit partly. No existing form multiplies.

## Prior art

Searched the owner's other local projects for division rules and found none. Then searched papers, standards and language references.

| Source | License | Pattern | Take |
|---|---|---|---|
| Two published notes that compare the three division rules | Papers | Both rank rounding toward zero last. One prefers the nonnegative remainder, one rounding down. The two agree for a positive divisor. | Pattern. B takes exactly the part they agree on. |
| The standard integer theory of the solvers behind the backend | Standard | Division with a nonnegative remainder. Division by zero has no fixed value. | Depend. The backend's operators are used as they are. |
| A survey table of division in about 100 languages | Encyclopedia | Each of the three rules is in wide use, so no reader can be assumed to know which one applies | Pattern. The record carries the table of cases. |
| A case study of a verified partitioning engine | Paper | Proofs about products of variables are unstable. Stating the needed algebraic facts explicitly is the cure. | Pattern. Measured here: products held, division by a variable did not. |

## Notes for A2

- One focused test per row of the table of cases, as the plan says, and one that a chain of squarings ends in the step budget and not in memory.
- Wrong variants that a real counterexample rejects: division that rounds toward zero, a remainder with the sign of the dividend, and `min` that returns its first argument.
- The comparison copy under `examples/variants/` is `crate_split`, as the plan says.
- Generated inputs do not change. Literals that occur in a program are already tried as values.

## As built

A2 built A, B and C on 2026-12-21. Its evidence is in the [0.3 plan](../roadmap/0.3-expressiveness.md). Where the build departs from the text above:

- **Blame.** A divisor that is not shown positive is blamed on the obligation and line that a read out of range gets in the same place: the guard, the clause, the result of the row or the refinement predicate. The reason is `divisor might not be positive`. The record put every such failure on the line of the function. No kind of line is added.
- **Refined divisors.** A divisor read from a list by position, or bound over a slice, is first asserted to satisfy its element type. That assertion is an obligation named `element satisfies its type`.
- **Triggers.** The backend uses a product, a quotient or a remainder that holds the name of a range binder as a term. The record assumed it did not. `min` and `max` give none.
- **Step cost.** The extra charge is the product of the two lengths minus one, so that an operation on short numbers costs one step as before. The divisor is checked before the steps are charged.
- **Long division** checks its own result. A defect ends with an internal fault and exit code 3. No program can reach it.
- **Deleted examples.** Five, as the record says. One of them tested the rounding up formula of program 09 at 119, 120 and 121 minutes. The copy tests it through `main` at 60 and 61 only.

