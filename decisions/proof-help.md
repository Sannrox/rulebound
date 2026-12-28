# Proof help (V1, I1)

Started 2026-12-21 for the [0.4 plan](../roadmap/0.4-verification.md). This record holds the result of the survey V1. The decision of I1 is added below when it is made.

## Survey result

Every open obligation was closed by hand with additions to the emitted source and no assumed fact: the 11 of the comparison copies and the 20 of the originals. None is false. The files, the full table and the script that rechecks them in about 85 seconds are in [sketches/verification](sketches/verification/README.md).

| Class | Meaning | Copies (11) | Originals (20) |
|---|---|---|---|
| 1 | The translation could propose it from the shape of the program | 2 | 11 |
| 2 | A person states a fact in the contract language, and the backend finds the proof | 7 | 6 |
| 3 | A person states a measure | 0 | 0 |
| 4 | A hand written proof body | 2 | 3 |
| 5 | Not closed | 0 | 0 |

What the survey found, in the order of what it costs to use:

1. **Seven of the 11 obligations of the copies close today, with no change to the tool.** In six the author states the missing fact as one more `ensures` on the helper it is about. In the seventh the two recursive tests of `caret_pick` are written with `all`. The rewritten copies are in the sketches under `today`.
2. **Two measure rules** close the two termination obligations. A recursive call that passes `g(xs)`, where `g` ensures a shorter list, shortens `xs`. A parameter that counts down to a lower bound other than zero has the distance to that bound as its measure.
3. **One rule replaces three of the four companions.** A recursive test that joins a test of one element with its own call by `and` or `or` equals `all` or `any` of that test. Stated as a checked lemma, it closes 10 of the 20 open obligations of the originals, and `caret_pick`, `lift_next_stop` and `shift_rest` prove without their companions, 233 lines and 26 directives. In the copies it closes one obligation, the one that `all` also closes.
4. **An induction step** proves a stated fact about a recursive function. 13 of 15 such facts need only the measure of the function and an empty body.
5. **A fact that relates two calls or two functions** has no place in a contract today. Two obligations need one: `charge` grows with the stay in program 09, and the alternative proof of `caret_pick`.
6. **Two obligations need a real proof.** `bracket_scan` takes 101 lines. Program 09 `main` ensures 4 takes an induction step and a line of arithmetic.

Three findings change other tasks of the plan:

- **A failed termination check hides later failures.** With the measure of `drain` added, three more postconditions fail that were not reported before. So the count of 11 open obligations is three short, and a proof line may not claim that its own obligation passed. The [verdict record](obligation-verdicts.md) takes that into account.
- **True facts can cost a proof.** In program 04 two proposed facts used together make a proved obligation fail. A proposal therefore needs a measurement on every program, and not only on the one it was made for.
- **Generated inputs.** A bound of 2000 found no counterexample, and it does not raise every count: `day_of_year` stays at 1 admitted call.

## What C0 showed

The survey's first finding was applied to the comparison copies, with no change to the crate. The table is in the [benchmark guide](../benchmarks/README.md).

- 13 of 16 copies prove, where 7 of 15 did. No copy uses a companion, and `lift_next_stop` and `shift_rest` prove alone once their recursive tests are written with `all` and `any`.
- Three obligations stay open as `prove` names them: `never_cheaper` in program 09, a fact that relates two calls. The termination of `drain` in program 10, which needs a measure the translation does not propose. `main` ensures 3 of `bracket_scan`, which needs a real proof.

## Decision for I1, first part

**Decided by the agent on 2026-12-21 under the rule in the [decision index](README.md): the translation gets no recognizer that turns a recursive test into `all` or `any`.**

- **Evidence.** The rule closes 10 open obligations of the originals and replaces three companions. In today's language it closes nothing: every copy that it would help proves once the author writes the test with `all` or `any`, which is also shorter. The rule would serve only programs written before 0.3, at the cost of a recognizer, a lemma per test and a known way to lose a proof, the one in program 04.
- **What takes its place.** The language form. The originals keep their companions as the record of 0.2.
- **Confidence.** High. To reverse it, build the rule from the survey's files. No program depends on its absence.
- **Also not built: the measure for a countdown to a bound other than zero.** It closes one obligation of an original and none of a copy.

## Decision for I1, second part, and for T1

**Decided by the agent on 2026-12-21 under the same rule. Two proposals are built, and 0.4 adds no syntax for measures or facts.** Both were prototyped in a private copy of the crate and measured on all 43 programs and copies. The patch and the measurements are kept outside the project and are built again in I2.

### A. The length of a list as a measure through a call

A recursive call that passes `g(.., xs, ..)` for the list parameter `xs` steps down the measure `len(xs)` when `g` has an `ensures` that makes its result shorter than that argument: `len(result) < len(xs)`, `len(result) == len(xs) - k` or `len(result) + k == len(xs)` with a positive literal `k`.

- **Where it fires.** On `drain` of program 10, in the original and the copy, and nowhere else. The emitted source of the other 41 files is byte for byte the same.
- **What it closes.** The termination of `drain`. One postcondition that was hidden behind it then shows. The copy proves when one existing clause of `remove` is written with `any`: `ensures unique(xs) implies not any(y in result, y not in xs or y == x)`.
- **Soundness.** The rule adds no fact, only a proposed measure. The backend checks the decrease from the clause of `g`, and that clause is an obligation of `g`. A misread clause costs a rejected measure and never a proof.
- **Wrong variants.** A `g` that returns the list unchanged, a `g` whose clause is false, a call that passes another list and a call that passes the list for another parameter of `g`: none proves, and `test` rejects each with a counterexample.
- **Cost.** About 60 lines in the translation. 8 recorded cases change, the `emit` and `prove` cases of program 10 and its copy.

### B. An induction for a stated fact

A function that returns `Bool`, has `ensures result`, is not recursive and calls a recursive function states a fact. The translation puts a lemma beside it with the same `requires`, the claim of its rows and an empty body, and the function calls the lemma in front of its rows. The backend then looks for the induction itself, which it does for a lemma and not for a function.

- **What it proves.** A fact stated directly about a recursive function, such as "a longer stay never costs less":

  ```
  fn charge_grows(t: Fair, shorter: Int, longer: Int) -> Bool
    requires 0 <= shorter and shorter <= longer
    ensures result
    when true => charge(t, shorter) <= charge(t, longer)
  ```

  Without the lemma this function stays open. The checker refuses the same fact as a clause of `charge`, since `charge` would stand in its own contract.
- **How a fact is used.** By its name, where it is needed: `when charge_grows(t, shorter, longer) => main(t, shorter) <= main(t, longer)`, or as a conjunct. With that row `never_cheaper` proves and the copy of program 09 with it.
- **What it does not prove.** A fact stated through a function that only calls the recursive one. `never_cheaper` as written, through `main`, stays open with the lemma, and so do the two facts of the original program 06. The fact must name the recursive function.
- **Where it fires.** On 6 functions in programs 06 and 09 and their copies. No verdict changes there. On a probe that restates every `ensures` of every recursive function as such a fact, 144 facts in 34 programs, no program that proves stops proving, and each lemma costs about 0.07 seconds.
- **Soundness.** The lemma has an empty body and no attribute, so the backend proves its claim for all admitted arguments or reports an error. It names only functions the fact calls, and the fact is not recursive, so there is no cycle. A failed lemma leaves the program unresolved.
- **Wrong variants.** A fact that is false for one rare input, a fact about a function that does not terminate, and a fact whose `requires` is too weak: none proves, and `test` or `run` rejects each that can run.
- **Cost.** About 80 lines in the translation. 14 recorded cases change, `emit` for the four files and `prove` for the three that are unresolved.

### No new syntax

- **A measure the author states.** Not added. After A no copy needs one. `graph` states the measure of `walk` in its companion, and it needs the long proof there in any case.
- **A lemma declaration.** Not added. A Boolean function with `ensures result` is the fact, B proves it, and its name in a guard uses it. The study's author wrote three facts in exactly this form without being told to.
- **Companions stay.** `graph` needs `reachability.dfy`. The other three stay with the originals as the record of 0.2. On the 27 programs in today's language one companion is in use, where four were.

### What stays open

- `main` ensures 3 of `bracket_scan` needs a proof of 101 lines by hand. No rule of this record produces it.
- A measure the translation does not find, and a proof that needs steps, still go to a companion in the language of the backend.

- **Confidence.** High for A. Medium for B: it serves one program today, and its use by a guard is an idiom an author has to be shown. The specification gets a short section on it.
- **To reverse.** Remove either rule from the translation and record its cases again. A copy that relies on B then goes back to unresolved. No other program changes.

## As built

I2 and T2 built A and B on 2026-12-21. The evidence is in the [0.4 plan](../roadmap/0.4-verification.md).

- **B fires on flat `when` rows only.** A fact whose body is a `match` or has a body under a row is left as it was.
- **The lemma has one clause for each row,** `guard implies result`, and not one joined claim. A failed fact then still names its row.
- **No cycle.** The lemma names only what the fact names, and only the fact calls it. The checker refuses every cycle of calls but a function calling itself, and the rule skips recursive functions.
- **Recorded cases.** 20 changed, and not 8 and 14: the `prove` cases of programs 06 and 09 and of the copy of 06 print what they printed, since a failed lemma is worded like the failure before it.
- **The wrong variant for a rare input** is a fact that is false only where a triangular number is 55. The spike's own variant is found by the witness search and would not have tested the lemma.
- **The two copies prove.** In program 10 one clause of `remove` is written with `any`. In program 09 the fact `charge_grows` is new and stands in the guard of `never_cheaper`. 15 of 16 copies prove, and with a copy in place of its original 26 of the 27 programs.

