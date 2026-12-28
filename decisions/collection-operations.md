# Collection operations (C1)

**Decided by the owner on 2026-12-20: A, B and C approved, D rejected, as recommended, with everything listed under the decision table.** C2 builds them. The text below is the record as it was decided on.

Written 2026-12-20 as a draft for the owner. The work item is C1 in the [0.3 plan](../roadmap/0.3-expressiveness.md). Six programs were rewritten in the proposed syntax and their hand translations given to the backend. The files, the commands and the full findings are in [sketches/collection](sketches/collection/README.md).

## Decision asked

Approve or reject each item. Each can be approved alone. The binder use of B needs A.

| Item | Form | Recommendation | If rejected |
|---|---|---|---|
| A | `all(x in xs, test)` and `any(x in xs, test)` | Approve | At least 21 of the 23 helpers stay |
| B | `a..b` to the right of `in`, the integers from `a` up to but not including `b` | Approve | 8 of the 19 helpers that A removes stay, the ones that test positions and not elements |
| C | `xs[i:j]` and `xs[:j]` beside today's `xs[i:]` | Approve, knowing the evidence is one helper in each of two programs. This lifts a non-goal of the plan. | `bump` in program 03 and `init` in `parcel_check_digit.rule` stay |
| D | `sum(x in xs, value)` and `count(x in xs, test)` | Reject for 0.3 | Nothing changes |

Approving an item also approves these, each stated in full below:

- With A: the wording added to a failed clause, under Diagnostics. Two recorded cases define a function with the generated name `all`. They test nesting depth and need new inputs with other names.
- With B: that a program with a range test the backend cannot use is not provable for now, and what `prove` says about it, under Proof translation.
- With C: the fault for a slice out of range, under C.

## Proposal

```
fn main(words: List<Word>, w: Word) -> List<Line>
  requires all(x in words, x <= w)
  ensures all(line in result, width(line) <= w)

fn decided(ballots: List<Int>, n: Int, o: Outcome) -> Bool
  match o
    Winner(w) => w in 0..n and all(c in 0..n, c == w or count(ballots, c) < count(ballots, w))
    Tied => not any(w in 0..n, all(c in 0..n, c == w or count(ballots, c) < count(ballots, w)))
```

### A. `all` and `any`

- `all(x in xs, test)` is true when `test` is true for every element of `xs`. `any(x in xs, test)` is true when it is true for at least one. On an empty list `all` is true and `any` is false.
- `all` and `any` join `len`, `ordered` and `multiset` as built-in names and follow their rule: a program cannot define a function with either name, and a parameter or field may still be called so.
- `x` is a new name, visible only in `test`. It has the element type of `xs`, with its refinement. A clash with a name that is visible at that point is an error: a parameter of the function, a pattern variable of the row, an enclosing `x`, or `result` in an `ensures`. Names of other rows and names of functions do not count, as for parameters today. This is stricter than pattern variables, which shadow a parameter silently today. No program in the corpus does that.
- `xs` is evaluated once and cannot use `x`. `test` is a Boolean expression and may use everything in scope.
- **Every element counts.** `test` must be defined for every element, also after the answer is known. The answer and the faults therefore do not depend on the order of `xs`, as rows do not depend on their order. A test that reads a neighbour guards itself, as in `all(i in 0..len(xs), i == 0 or xs[i - 1] <= xs[i])`.
- The forms nest and are ordinary Boolean expressions, in bodies, contracts, refinements and examples.

### B. Ranges

- `a..b` stands for the integers `a`, `a + 1` up to `b - 1`, in that order. It is empty when `b <= a`, so `0..len(xs) - 1` is safe on an empty list.
- **It stands to the right of `in` and nowhere else.** That covers the binder, `all(i in 0..n, ...)`, and the membership test, `x in a..b` and `x not in a..b`, which says `a <= x and x < b`. A range is not a list value. None of the six rewritten programs wanted one, and it can be allowed later without changing a program.
- `..` binds weaker than `+` and `-`, so `i in 0..len(xs) - 1` reads as `i in 0..(len(xs) - 1)`. It does not chain. Spaces around it are allowed, as in `w.next .. result.next`.

### C. Two-sided slices

- `xs[i:j]` holds the elements from position `i` up to but not including `j`. It requires `0 <= i and i <= j and j <= len(xs)`. `xs[:j]` is `xs[0:j]`. `xs[i:]` keeps its meaning.
- A slice with `j < i` is a fault, where a range with `b < a` is empty. A slice reads positions of a list, like an index. A range only counts.
- `xs[i:]` keeps today's fault and its wording. The two new forms have the same class and exit code and name both ends: `run bounds: main([1]): slice 3:1 is out of range for a list of length 1 at ...`.

### Diagnostics

A failed contract clause already lists the names it read with their values. A failed `all` adds the first element that fails, and an `any` that holds inside a failed clause the first element that holds. Today's message for the first line of the proposal, with the addition at its end:

```
run requires: main([3, 9], 5): requires clause 1 failed: `all(x in words, x <= w)` with words = [3, 9], w = 5, all(...) false at x = 9
```

Class, exit code and the JSON shape do not change. The JSON form carries this text in its `diagnostic` field, as today.

## Evidence

X1 counted 10 collection items in 6 of 10 programs and 23 recursive helpers written only because of them ([report](../design/unfamiliar.md)). Six items ask for exactly A. X1 names an index range in two of them (C2, C8), and the rewrites use a range in five of the six programs, which is B.

| X1 item | Program | Helpers today | Left with A and B | Left with C too |
|---|---|---|---|---|
| C1 | 02 | `in_order`, `no_failure` | 0 | 0 |
| C2 | 03 | `valid`, `beats_rest`, `some_winner`, `agrees` | 0 | 0 |
| C3 | 03 | `count` | 1 | 1 |
| C4 | 03 | `zeros` | 1 | 1 |
| C5 | 03 | `bump`, `same_prefix` | 1 | 0 |
| C6 | 04 | `each_fits`, `flatten`, `all_fit` | 1 (`flatten`) | 1 |
| C7 | 06 | `any_match` | 0 | 0 |
| C8 | 08 | `clashes_exact`, `merged_exact`, `within` | 0 | 0 |
| C9 | 10 | `unique`, `all_above`, `all_present`, `kept`, `subset` | 0 | 0 |
| C10 | 10 | `remove` | 1 | 1 |
| Total | | 23 | 5 | 4 |

A helper counts as gone when its recursion is gone. Where a name helps the reader, the rewrite keeps a one row function such as `unique`, which is then a definition and no longer a proof by recursion. `greedy` in program 04 is a twentieth helper of the same kind that X1 did not count. It also loses its recursion.

### What the rewrite measured

| Measure | Today | With A to C |
|---|---|---|
| Functions in the 6 programs | 58 | 45 |
| Recursive functions | 33 | 13 |
| Lines of code, without comments and examples | 319 | 267 |
| Programs the backend proves | 2 (02, 04) | 3 (02, 04, 06) |
| Open obligations in the other programs | 15 in 4 programs | 5 in 3 programs |
| Backend time per program | About 1 s | Unchanged |

| Program | Open today | Open with A to C |
|---|---|---|
| 03 | `bump` ensures 3, `tally` ensures 2, `main` ensures 1 | `tally` ensures 2, `main` ensures 1 |
| 06 | `deny_only_removes`, `order_free` | None. Both properties about joined rule lists prove. |
| 08 | `walk` ensures 2 and 4, `main` ensures 1 | `main` ensures 1 |
| 10 | 7 obligations, 2 of them termination | 2: `drain` termination and the preconditions of its recursive call |

- These numbers hold for the translation in the next section. A first translation that put every quantifier in index form and passed no element refinements left program 04, which proves today, open. The two rules that fix it are marked there.
- For each of the 20 helpers, the backend proved that the quantified form equals the recursive one for all inputs ([equivalence.dfy](sketches/collection/equivalence.dfy)). That is the evidence that every clause still says what it said, since the sketches cannot run. No example line changed.
- **What C adds was not measured apart from A and B.** It removes `bump`, and with it the open clause `bump` ensures 3. Whether that clause would also close with `bump` kept is not known. `init` in `parcel_check_digit.rule`, whose comment says it exists only because slices are one-sided, was not rewritten.
- One contract did change at its edge. `all_present(xs, lo, hi)` requires `lo <= hi`, and `all(k in lo..hi, k in xs)` is true for a reversed range. An earlier clause covers both uses in program 10.
- The termination obligation of `all_present`, which no measure could be supplied for (X1 O17), is gone with its recursion.

The two earlier drivers named in the plan:

- **Duplicate sums in `fifo_lots.rule`.** Only D removes them, and D is not recommended. `total` and `picked` stay.
- **Minimum and maximum in `lift_next_stop.rule`.** These are two-argument helpers, which X1 filed under arithmetic (A5). The [arithmetic record](arithmetic.md) proposes `min` and `max`.

## Proof translation

Four translations were run on all six programs. No single uniform form was best. This table is the one that gave the numbers above.

| Form | Backend form | Already emitted for |
|---|---|---|
| `all(x in xs, T)` | `forall k :: 0 <= k < \|xs\| ==> T` with `xs[k]` for `x` | Element refinements and `ordered` |
| `any(x in xs, T)` | `exists x :: x in xs && T` | New. The index form leaves program 06 open. |
| `all(i in a..b, T)`, `any(i in a..b, T)` | `forall i :: a <= i < b ==> T`, `exists i :: a <= i < b && T` | New, same shape |
| `x in a..b` | `a <= x < b` | Comparison |
| `xs[i:j]` | `xs[i..j]`. The backend checks the bounds itself, as for `xs[i:]` today. | `xs[i:]` |
| Inside a test, the bound name and every read of an element whose type is refined | The value, followed by a checked assertion of the refinement | New. Without it program 04 stops proving, and an `any` over refined elements cannot show its test defined ([probes](sketches/collection/probes)). Today's hint covers position 0 only. |

The backend checks that `T` is defined for every element in range, which is the rule at run time. So `prove` never accepts a test that `run` would fault on. It can fail to show that a test is defined where `run` succeeds, and that is reported as unresolved.

Rules the build needs:

- **The test stays inline.** Naming each test as a predicate, which the literature suggests against missing triggers, was worse on five programs and turned program 02 from proved to open.
- A list that is not a name may be bound once or repeated at each use. Program 10 gave the same result both ways.
- The assertion of a refinement was measured inside tests only. Applied to every read of program 04 it gives the same result. Its effect on the 19 programs that prove today is not measured, so C2 limits it to tests.
- The rule for `any` rests on one program. C2 reruns all four forms on the comparison copies and keeps the form that proves most. That is a choice inside the translation and changes no meaning.

One limit of the backend, found by probing and in none of the six programs:

- **The backend can only use a range test that reads its name directly as an index, as an argument of a call or as an operand of `in`.** `all(i in 0..n, i < m)`, `all(i in a..b, i != x)` and `all(i in 0..len(xs) - 1, xs[i + 1] > 0)` do not. For each the backend warns that it finds no trigger, and the tool treats a backend warning as a failed run, so one such test would leave a whole proved program unresolved. The last one proves when written as `all(i in 1..len(xs), xs[i] > 0)`. Such programs still run and test.
- **Proposed handling, decided with B.** The shape is visible in the source. The tool finds it before calling the backend, and `prove` reports the program as unresolved with a line that names the test and the reason: `unresolved: main requires clause 1 (line 20): the backend cannot use a range test that reads i only inside a comparison or arithmetic`. So such a program cannot be proved for now, and it says why. The rule that backend warnings fail a run is not loosened, because the companion lint leans on it.
- **A way out that was probed and is not proposed.** A marker in the translation silences the warning ([two probes](sketches/collection/probes)). An `all` test of this shape can then be proved where it stands, but the fact cannot be used afterwards, not even to restate it in an `ensures` or to pass it to a recursive call. An `any` of this shape cannot be proved at all, since the tool has no witness to offer. C2 may find a better translation. Until it does, the shape is reported as above.

## Options cut

| Option | Why cut |
|---|---|
| D, `sum` and `count` in the same form | The surface is free, since the binder is the same. The proof is not. The backend has no such form, so each use becomes a generated recursive function, which is what the author writes today, with the direction of recursion fixed by the tool. X1 asked for a count once (C3) and never for a sum. Adding D later reserves both names, and program 03 defines a function `count`. |
| Stop at the first deciding element | Cheaper at run time. The answer would depend on element order whenever a later element is undefined, and the backend would demand more than the runtime. |
| `forall x in xs: test` as a prefix form | Needs a rule for where the test ends. The call form ends at its parenthesis and nests without one. |
| Lambdas, `map`, `filter`, comprehensions | A function value or a list builder is a new kind of expression in every stage. X1 has three items that only these would answer (C4, C10 and `flatten` in C6). |
| Quantifying over a type, not a list | Not executable. |
| Generic helper functions | Would let one `unique` serve every program. It adds type parameters to the whole language for 5 helpers. |

## What stays inexpressible

Nothing becomes expressible that was not. With A to C approved, 4 of the 23 helpers stay recursive: `count`, `zeros`, `flatten` and `remove`. The duplicate sums in `fifo_lots.rule` and `repeat` in `run_length.rule` stay as they are. With C rejected, `bump` in program 03 also stays.

## Complexity ledger

| Item | Payer | Kind | Decision |
|---|---|---|---|
| A recursive predicate for every "for all" and "for some" | Author, reader, prover | Accidental | Remove with A |
| A binder inside an expression | Reader, every compiler stage | Essential for A | Keep, one form only |
| Two reserved names, `all` and `any` | Author | Essential for A | Keep |
| Index ranges as a second kind of quantifier | Reader | Accidental | Combine. A range stands to the right of `in`, so A needs no second form. |
| A second and third slice form | Reader, every stage | Uncertain | Keep, on thin evidence. The backend has the form and checks its bounds, so the cost is the parser, one fault and their tests. The gain is two helpers in two programs. |
| Ranges as list values | Every stage | Uncertain | Cut. No program used one. |
| Run time cost of testing every element | Runtime | Accidental | Keep. Lists in tests are short and the step budget reports the rest. |
| `sum`, `count`, list builders | Every stage | Uncertain | Cut for 0.3 |

The [scope rationale](../design/scope.md) deferred quantifiers as uncertain and asked to review that before standardizing helpers. X1 is that review.

## Reuse decision

- **Job.** Reduce a finite list to one Boolean by testing each element, in code and in contracts, with the same answer at run time and in the proof.
- **Verdict.** Generalize.
- **Concept.** The built-in call form of `len`, `ordered` and `multiset`. The word `in`. The index quantifier the proof translation already emits for element refinements and for `ordered`. The suffix slice and its bounds rule.
- **Edge.** Nothing leaves the compiler. No new module, dependency or stored format. New are one binder scope, the range after `in` and two reserved names.
- **Searched.** `BUILTINS` in the checker, the quantifier and slice emission in the verifier, sections 2 and 3 of the specification, the scope rationale for quantifier and unique, the stress report. No candidate fits fully. `ordered` is a fixed quantifier and `multiset` compares only whole lists.

## Prior art

Searched the owner's other local projects for quantifiers and found none. Then searched code hosts, papers and issue trackers for bounded quantifiers that run and are also proved.

| Source | License | Pattern | Take |
|---|---|---|---|
| A contract language standard with `for all` and `for some` expressions | Standard | Both forms are executable and range over a list or an index range | Pattern |
| A recent proposal for range quantifiers in a contract language for a C-like language | Public issue | A half-open range binder, a linear loop at run time, a triggered quantifier for the solver | Pattern |
| A model checker for a systems language | Open source | Half-open ranges | Pattern |
| Two papers on quantifier triggers in a program verifier | Papers | A quantifier whose test holds no function application gets no trigger, and the solver then ignores it. Naming the test as a predicate is the usual advice. | The first half holds here, see the limit above. The advice was tried and skipped, since it lost proofs. |
| A checker for generated artifacts with `all`, `any`, `count` and `sum` under a fixed bound of 256 | Paper | Unrolls every form at compile time | Skip. Our lists have no fixed bound. |
| This project's own `ordered` | Local | An index quantifier emitted as a named predicate | Reuse |

## Notes for C2

- One focused test per form, as the plan says. Each needs a wrong variant that a real counterexample rejects: an `all` that skips the last element, an `any` that is true on an empty list, a range that includes its end and a slice that is off by one.
- One focused test that program 04, rewritten, still proves. It is the program the first translation broke.
- Comparison copies go under `examples/variants/`. Copies of `lift_next_stop`, `caret_pick` and `shift_rest` first need the owner's rule for [companion attachment](checked-induction.md).
- Generated inputs do not change.

## As built

C2 built the approved items on 2026-12-20. Its evidence is in the [0.3 plan](../roadmap/0.3-expressiveness.md). The build departs from the wording above in these places. None changes what a program means.

- **`any` over a list** is stated twice, over positions and over elements, joined by `or`. The form over elements alone, as in the table, loses one recorded proof, and the form over positions alone loses program 06.
- **A list that is not a plain name** is bound once before the quantifier.
- **The refinement of an element** is asserted once in front of the test for the bound name and at each read by position inside a test. Each assertion is an obligation named `element satisfies its type`.
- **Recursion on a prefix.** A function that recurses on `xs[:len(xs) - k]` with a positive literal `k` gets the list length as its measure.
- **The unusable range test.** The tool treats a test as usable when it reads the name as a direct part of an index, a slice, a call, a membership on a list or a built value. That is wider than the sentence above. It misses three classes of shapes the backend also rejects, 35 of 178 shapes tried. Those end unresolved with the reason `The backend cannot use the test of an all or any in this program.` and name no test.
- **Changed in 0.4.** The rule for the unusable range test and its wording were replaced by task G1, see [proof messages](proof-messages.md). The tool now looks at the whole term, and no measured shape reaches the backend unflagged.
- **The reported line** for an unusable range test carries the quoted source line, as other unresolved lines do.
- **`x in a..b`** follows its definition `a <= x and x < b`, so `b` is not evaluated when `x` is below `a`. A binder evaluates both ends.
- **Faults.** Whether a test faults does not depend on the order of the elements. When several elements fault, the report names the first in list order.
