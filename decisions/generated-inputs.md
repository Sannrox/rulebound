# Generated inputs that reach every row (R1)

**Decided by the agent on 2026-12-21 under the rule in the [decision index](README.md), and built the same day.** The work item is R1 in the [0.4 plan](../roadmap/0.4-verification.md). What the build measured and chose is under "As built" at the end. A spike prototyped every option below in a private copy of the crate and measured it. Its code and tables are kept outside the project and are built again in R1.

## The problem

`test` finds a mistake in a row only when a generated input takes that row. A helper function gets its own inputs. A body under a row gets only the inputs of its function that take the row. M2 measured the loss: of 80 planted gaps that need particular data, `test` finds 77 in the helpers and 27 in the nested bodies that replaced them.

## What the spike measured

Coverage at the default bound, on the 27 programs and the 15 copies of that day:

| Group | Functions | Rows | Rows under a row | Never taken |
|---|---|---|---|---|
| 27 programs | 205 | 479 | 0 | 3 |
| 15 copies | 108 | 270 | 36 | 4 |

- All 7 rows that are never taken can be taken. An example takes each of them.
- So rows that are never taken are rare. Three of the four planted families sit in rows that are taken, by 10 and by 46 of 250 inputs. Too few inputs take them, and that is the larger part of the loss.
- In the programs of all recorded cases, 27 of 1262 rows are never taken. One is dead. 17 sit behind a test for one number that is not in the program, on purpose. 9 are only not found.

Strategies, with the examples removed so that only generation counts. The ceiling for the 80 is 77, since three planted gaps cannot fail in a copy.

| Strategy | Never taken rows reached, of 7 | Planted gaps found, of 80 | Gaps of a second set, of 64 | Extra inputs | Functions whose counts change |
|---|---|---|---|---|---|
| Today | 0 | 27 | 39 | 0 | 0 |
| Bound 1000 | 0 | 43 | 45 | 84504 | 174 |
| Bound 4000 | 0 | 47 | not run | 306306 | 174 |
| A second pass only for a body with a row never taken | 7 | 38 | 39 | 459 | 5 |
| A second pass for every body under a row | 7 | 66 | 60 | 4808 | 13, none in the 27 programs |
| Guards on the path read as `requires` | 2 | 27 | 39 | 27 | 5 |
| Putting one element in front of a list only | 1 | 57 | 54 | 2782 | 7 |

- The second set was written for the spike before any strategy ran on it: six programs, 64 planted gaps.
- No admitted count falls under any strategy. `main` of program 05 goes from 30 tried and 1 admitted to 183 tried and 129 admitted.
- Output is the same on every run. No `checked` turns into `unresolved` in the recorded cases.

## Decision

1. **A second pass for every body under a row, and for every body with a row no input took.** After the normal pass such a body is searched like a function of its own, with up to the bound of inputs. The inputs are neighbours of admitted inputs that took the row above: the same input with one place changed. An integer becomes a literal of the program or a number next to one. A variant or a Boolean becomes another candidate. One element of a list is replaced, or one is put in front. Neighbours are dealt in a fixed order, skip inputs already tried and run like any other input.
   - **Why.** It finds 66 of the 80 where today finds 27, and 60 of 64 on the second set, for 4808 more inputs and 0.2 seconds over the corpus. The stricter form, only for rows never taken, finds 38 and leaves the measured loss in place.
   - **What changes for existing programs.** Counts change for a function with a body under a row, which exists only in the copies, and for the 5 functions with a row never taken, in programs 05 and 09, their copies and the copy of `caret_pick`. The other functions of the 27 programs print what they print today.
   - **`--bound`.** It keeps bounding the normal pass and also bounds each second pass. So a function can try more inputs than the bound, by at most the bound per body that gets a second pass. The runner notes say so.
2. **`test` reports rows no input took.** A suffix on the `cases` line, when the search ran to its end: `1 of 8 rows not taken: line 28`. No new kind of line. It is the only measure that shows the rows no strategy reaches. `prove` keeps its witness lines as they are.
3. **Not built: trying values that a later bound excludes.** The generator reads a bound such as `b > 0` off a `requires` and never tries `b = 0`, also when an earlier part of the contract would fault on it. `test` then passes where `run` faults. Of 98 bounded parameters in the corpus none is affected, and `prove` reports the fault as an open obligation. The fix is about 110 lines for no program of the corpus. It is listed as a known limit in the runner notes.

- **Evidence.** The tables above.
- **Confidence.** High that a second pass per nested body is the right mechanism. Medium for its constants: the number of seeds per row and the choice of seeds were tuned on one program, and the person who wrote the strategy also wrote the second set. The review of R1 writes a third set of its own.
- **To reverse.** Remove the second pass and the suffix and record the changed cases again. No program depends on either.

## What the build must show

- The 80 planted gaps and the 64 of the second set, before and after, with the examples removed.
- A third set written by the reviewer, on programs the build has not seen.
- Admitted counts of the 27 programs do not fall. Every recorded count that changes is listed with its function.
- The constants are fixed and named in the crate, each with a test that fails when it changes.
- An input from the second pass that hits the step budget must not turn a `checked` function into `unresolved` when the normal pass alone would have passed. The record of the build says how that is ensured.
- Whether the examples of a program serve as further seeds. The spike did not measure it. It is taken only if it finds more of the three sets and changes no further count.

## Reuse decision

- **Job.** Choose more inputs for a part of a function that the first inputs reach rarely or not at all.
- **Verdict.** Generalize. The generator already holds candidate pools per type, the literals of the program and a fixed order. The second pass reuses the pools, the literals, the run of one input and the tally. New are a trace of the rows an input took and the neighbours of an input.
- **Edge.** Nothing leaves the crate. No randomness and no new dependency.
- **Searched.** `Gen`, `probe`, `mix` and `literals` in the generator, the run of a body in the runtime, the report lines in the runner.

## Prior art

Searched the owner's local projects, which hold no test generator of this kind. Then searched papers and practitioner notes on 2026-12-21 for generation guided by coverage and for targeted generation.

| Source | Pattern | Take |
|---|---|---|
| A paper on property tests guided by coverage | Keep an input that reaches new code in a pool of seeds and mutate it. Mutation works on the typed structure of a value, not on bytes. | Pattern. The neighbours of an admitted input are such typed steps, dealt in a fixed order in place of random ones. |
| Two papers on targeted property tests | A search strategy steers the generator through a neighbourhood function, which can be derived from the generator. Hill climbing can stop at a local best. | Pattern for the neighbourhood from the candidate pools. No utility value and no climbing: one step from seeds that took the row above. |
| A survey of runners for such tests | The seed pool and the mutators are the two parts that differ between tools | Pattern. Seeds per row and the kinds of neighbour are the two named constants of the build. |
| Generators that enumerate small values in a fixed order | Deterministic order, small values first | Already taken by the generator. |
| Generators that solve the path condition of a branch | A solver finds an input for a branch | Skip. It brings a solver into `test`, which must work without the backend. |

Edge cases the sources name and the build keeps: a seed is kept per row and not per run, so a rare row keeps its seed. Inputs already tried are skipped. A step that leaves the valid inputs is dropped by the same admission check as any input. What stays out of reach is a row that needs two places changed at once, which the sources meet with longer mutation chains.

## As built

R1 built items 1 and 2 on 2026-12-21. The evidence is in the [0.4 plan](../roadmap/0.4-verification.md).

- **The numbers of the prototype hold.** With the examples removed, `test` finds 66 of the 80 planted gaps where it found 27, 60 of the 64 of the second set where it found 39, and 45 of 49 single mutations in the copies where it found 38. The originals are unchanged at 77 and 40.
- **Cost.** Over the 27 programs and 16 copies, 59547 inputs are tried where 54708 were, in 1.5 seconds where it took 1.3. No tried or admitted count falls. In the 27 programs two functions change: `main` of program 05, from 30 tried and 1 admitted to 267 and 199, and `charge` of program 09, from 250 and 29 to 354 and 100.
- **No cap per function.** The prototype stopped a function at 1000 further inputs. The build follows the decision: the bound for each body. The copy of program 01 therefore tries 1250.
- **Constants.** 8 seeds for each row, 64 integers near a literal, lists changed to a depth of 3, and four kinds of change: a number, a candidate, an element in front, an element replaced. Each has a test that fails when it changes.
- **The second pass runs only after a clean first pass.** A function that is unresolved or has a counterexample prints what it printed before.
- **Step budget.** An input of the second pass that runs out of steps counts as tried and nothing else. It cannot turn a checked function into an unresolved one.
- **`prove` is unchanged.** Its witness step uses the first pass only. So `test` can find a counterexample that `prove` does not look for.
- **Examples as seeds: measured and not taken.** They find one gap fewer on the 80, at most one more on the second set, and would change further lines.
- **Recorded cases.** 30 changed, all `test`, checked by script against a copy made before the build. No program recorded as passing gained a counterexample. In one wrong variant that already failed through `main`, the function `find` now has a counterexample of its own.
- **A limit the tables do not show.** A gap behind a number late in the list of candidates is missed at the default bound: with two more numbers in the program the nested case is missed at 250 and found at 500. Part of it is the older limit of ten integer candidates, which the helper form meets with four more numbers. The runner notes list it.


## Review

An independent review on 2026-12-21 planted a third set of 34 gaps in the four programs with nested bodies. `test` finds 27, at the default bound and at 2000. On the thermostat, the stack calculator and `caret_pick` it finds 24 of 25. Six of the seven misses are in the copy of `bracket_scan`: the wrong result breaks no clause of the function that holds the body, only the contract of `main`, whose inputs run out at 30. The second pass cannot reach them, since it checks a body against its own function. The runner notes list this limit. Searching through callers is not built: the corpus has one such function, and stating the property on it closes the gap. Suffix, determinism, replay with `run` and admitted counts showed no defect.

The review also noted that an input of the second pass whose failure does not replay counts as flaky, while one that runs out of steps counts as tried. Evaluation is deterministic, so no program reaches it. It stays as built.

## A third pass over called functions (2026-12-27)

**Decided by the agent and built the same day**, after the owner agreed to improve `test` until it finds a wrong claim about the [first real program](../design/real.md#a-lease).

- **The problem.** The claim says that a renewal never moves the end of a lease earlier. It breaks only when a renewal is granted, and that takes a held lease, its holder and its token in one input. The function that states the claim has one row, so the second pass skips it. 10000 inputs of the normal pass do not find the fault.
- **The pass.** After the second pass, a function whose inputs took rows of other functions gets up to the bound of further neighbours. The seeds are the first input that took each row anywhere, newest row first. When those lead to no new row, up to 8 inputs for each row are taken, as in the second pass. A new row starts it over with the first inputs.

| Mistakes planted in the correct programs, of 818 each | Before | One input for each row | 8 for each row | One, then 8 |
|---|---|---|---|---|
| Sample 7, used to choose | 646 | 653 | 649 | 656 |
| Sample 99, not used for the prototype before it | 656 | not run | 662 | 663 |
| Sample 2027, run once on the build | 666 | not run | not run | 676 |
| Finds the claim at the default bound | No | No | Yes | Yes |

- No sample loses a mistake that was found before. The [script](sketches/inputs/planted.py) plants them.
- **Review.** A fresh reviewer repeated the numbers and found the normal and second pass unchanged in 2328 comparisons. It found gaps in the contract, since closed, and errors in these notes.
- **Effect on recorded cases.** 135 of 1790 change, all `test`. No tried or admitted count falls. Two wrong programs that passed are now rejected: the wrong version of study program 10, so `test` finds all ten, and the variant of `caret_pick` that picks the oldest call.
- **Cost.** 333476 inputs instead of 194354 over the 56 correct programs, and 12 seconds instead of 5.
- **Limit.** The wrong claim about a stale write needs a bound of 2000, since none of the first 500 inputs meets its `requires`. `test` reports it as unresolved, and `prove` leaves it open.
- **Confidence.** High that the pass helps, medium for its order and the 8.
- **To reverse.** Remove `third_pass` and record the changed cases again. No program depends on it.

### Reuse decision

- **Job.** Lead inputs to parts of a program that a function reaches only through its calls.
- **Verdict.** Generalize. The second pass already keeps the inputs that took a row, picks varied ones and makes neighbours. The trace now covers rows of every function.
- **Edge.** Nothing leaves the crate. No randomness and no new dependency.
- **Searched.** `Trail`, `Rows`, `pick` and `neighbours` in the search, `rows_chosen` in the runtime. The prior art is the table above: keep an input that reaches new code and change it.
