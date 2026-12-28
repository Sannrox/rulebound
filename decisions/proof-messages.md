# Proof messages (G1)

**Decided by the agent on 2026-12-21 under the rule in the [decision index](README.md), and built the same day.** The work item is G1 in the [0.4 plan](../roadmap/0.4-verification.md). What the build chose and corrected is under "As built" at the end.

No verdict, no exit code and no kind of the JSON output changes. Only the reason printed on an unresolved line of `prove` changes, in plain output and in the `detail` field. To reverse any item, restore its old text and record the changed cases again.

## Evidence

The study's author listed these messages as unclear or misleading ([report](../design/unfamiliar.md), section 7). The three builds of 0.3 added two more. Counts are recorded cases whose output holds the text, on 2026-12-21, of 1541.

| Item | Message today | Cases |
|---|---|---|
| 1 | A line without a cause repeats one sentence with the exit code and the last line of the backend, which carries its product name | 99 |
| 2 | A termination failure tells the author to supply a clause the language does not have | 6 |
| 3 | A failed postcondition does not say on which row | 57 |
| 4 | A range test the backend cannot use, in three shapes the tool does not recognize, ends with a reason that names no test | 9 with either wording |
| 5 | A failure inside the backend prints its internal text | 0, found by the A2 build |

## Changes

### 1. A line without a cause

Old:

```
the generated program did not verify as a whole (exit code 4, 8 errors reported). [last line of the backend]
```

New, as decided in the [verdict record](obligation-verdicts.md), option A:

```
the program is not proved. Failed: bump ensures clause 3 (line 60), tally ensures clause 2 (line 69), main ensures clause 1 (line 92)
```

- More than three failed obligations: the first three in source order, then `and N more`.
- The backend ended with a failure the tool could place on no obligation: `the program is not proved. The backend named no obligation`.
- A timeout, a backend that could not be started and a missing backend keep their text.
- The note about checked proof hints stays at the end, as today.
- The line claims nothing about its own obligation, for the reason given in the verdict record.
- The product name and the exit code of the backend leave the output. They told an author nothing, and the project names its backend nowhere else.

### 2. Termination

Old: `cannot prove termination; try supplying a decreases clause; decreases expression at index 0 must be bounded below by 0`, and `decreases expression must be bounded below by 0`.

New:

- The translation proposed a measure: `termination is not shown. The measure tried is len(held), n`, with the measure written in the contract language.
- It proposed none: `termination is not shown. No measure was found`.
- A measure from a companion: `termination is not shown with the measure of [companion]`.

### 3. The row of a failed postcondition

Old: `a postcondition could not be proved on this return path`.

New: `a postcondition could not be proved for row 2 (line 14)`, when the backend names the return path and it maps to one row. For a body under a row, the innermost row. When it does not map to one row, the old text stays.

### 4. Range tests the backend cannot use

- **The rule.** The A2 build measured a rule that looks at the whole term: a call, a read, a slice, a membership, a built value, a product, a quotient or a remainder gives a usable term when it reads the name directly and holds nothing that spoils it. What spoils a term: `+` and `-` on integers, a minus sign on anything but a literal, `min` and `max`, a comparison, `not`, `and`, `or`, `implies`, a range test, `all` and `any`, a division or remainder by anything but a positive literal, a checked read of a refined element, a built value of a refined type, a negated `is` or one that names more than one constructor, `not in`, and a name bound by an inner test.
- **Evidence.** On 1928 tests, of which the backend rejects 1025, this rule flags no test the backend accepts and lets none through. Today's rule lets 282 through. The rule is in the crate for products, quotients and remainders and is now used for every kind of term.
- **Wording.** Old: `the backend cannot use a range test that reads i only inside a comparison or arithmetic`. That is no longer true of every flagged test. New: `the backend cannot use this range test. It needs i as an index, an argument or a factor in a term with no +, -, comparison or checked value in it`.
- The two cases that record the old limit, `t.collection.unusable.missed` and `.missed.checked_read`, then print the tool's own line. The generic reason `The backend cannot use the test of an all or any in this program.` stays in the crate for a warning the rule did not foresee.

### 5. A failure inside the backend

New: `the backend failed internally`, with none of its text. The line stays unresolved.

## Not changed

- The backend's own wording for a failed assertion, a failed precondition and an index out of range. Each names a cause an author can find, and none names a product.
- `test`, `run`, `check` and `emit`.
- The JSON kinds and the exit codes.

## What the build must show

- For every recorded case it records again, a check by script that the exit code, the kinds and every line that is not an unresolved reason are unchanged, and that every changed reason is one of the five items above. The cases are listed by family with their count.
- No case that proves today changes at all.
- One focused case per item. For item 4, a unit test over the measured shapes, as today.
- A wrong program per rule of item 4 is not needed: the check only withholds a proof, and a test it flags is never sent to the backend.

## Reuse decision

- **Job.** Say on an unresolved proof line what failed, in the words of the language.
- **Verdict.** Reuse. Tags, layout and blame already map a backend failure to an obligation and a line. The measure search already holds the measure it proposed. The whole term rule is in the crate for three operators.
- **Edge.** Nothing leaves the crate. No new kind of line.
- **Searched.** `blame`, `evidence`, `run`, `measure` and `instantiable` in the verifier, and the recorded reasons of all 1541 cases.

## As built

G1 built all five items on 2026-12-21. The evidence is in the [0.4 plan](../roadmap/0.4-verification.md).

- **Counts.** 96 recorded cases changed, checked by script against a copy made before the build: 87 under item 1, 6 under item 2, 47 under item 3 and 9 under item 4. The table at the top counted 99 and 57 for items 1 and 3, which was too high. Item 5 changed no case.
- **Two cases lost lines, as item 4 intends.** `t.collection.unusable.missed` and `.missed.checked_read` went from 7 and 10 unresolved lines to 1 each. The tool now finds the range test itself, the backend is not run, and only the test is listed. Their exit code is unchanged.
- **Order of the failed list.** By the source line of the obligation, then by the order of the report.
- **A failure outside every function** is put on the line for the whole program, and that line counts as a named obligation.
- **Row of a failed postcondition.** The number counts within the body of the row and the line is that of the row. A function with one row also says `for row 1`. The backend names one failing path for each postcondition, so `for row 2` does not say that the other rows hold.
- **Termination.** Two failures about one function give one reason. A failure inside a lemma of a companion reads `termination is not shown with the measure of` and the name of the companion, also when the lemma states no measure.
- **A failure inside the backend** is recognized by its own internal error message or by a backend ended by a signal. Every line without a cause then reads `the backend failed internally`. A line that was blamed before the failure keeps its reason.
- **The range test rule** equals the backend on a unit test of 144 shapes. The shape `all(r in k..i, quiet(xs, r, r + 1, len(xs)))`, which C0 met, is now reported with its test. The cause is `r + 1`.
- **No emitted source changed.**

