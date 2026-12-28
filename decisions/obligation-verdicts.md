# A verdict per obligation (O1)

Written 2026-12-21 for task O1 of the [0.4 plan](../roadmap/0.4-verification.md). **Option A is decided by the agent under the rule in the [decision index](README.md) and was built in G1 on 2026-12-21. The owner decided against B and C on 2026-12-28, see the [decision index](README.md).**

## The problem

A program is reported proved only when the whole generated source verifies. When one obligation fails, every obligation of the program is printed as unresolved. Program 03 prints 114 unresolved lines, and 3 of them name a real problem. The study's author filtered the output to find them ([report](../design/unfamiliar.md), section 7). The same holds for every unresolved program: 8 programs, 20 lines that name a cause, several hundred that do not.

A line without a cause reads `the generated program did not verify as a whole (exit code 4, 8 errors reported).` followed by the last line of the backend. It tells the author nothing about that obligation.

## What the backend knows

The backend checks each generated function on its own. For a function it assumes the contracts of the functions it calls and may read their bodies. So when it reports no failure for an obligation, that obligation holds if the functions it relies on are well defined and keep their contracts. If one of them failed, the obligation holds under a condition and not outright.

## Options

| Option | What changes | May call an obligation proved | Trust rule |
|---|---|---|---|
| A | The text of the lines without a cause. Every line stays unresolved, and exit codes and the JSON kinds stay. | Only when the whole source verifies, as today | Unchanged |
| B | A fourth kind next to `checked`, `proved`, `counterexample` and `unresolved`, for an obligation the backend did not fail in a program that is not proved | Only when the whole source verifies | Unchanged, but the JSON shape the owner approved gains a value |
| C | An obligation is reported proved when it did not fail and nothing it relies on failed | Also in a program that is not proved as a whole | Loosened |

### A. Say on each line where the causes are

A line without a cause names the obligations the backend did fail:

```
unresolved: valid termination (line 8): the program is not proved. Failed: bump ensures clause 3 (line 60), tally ensures clause 2 (line 69), main ensures clause 1 (line 92)
```

- The lines that name a cause are unchanged.
- With more than three causes the line names the first three and the count.
- When the backend gave no usable report, as for a timeout or a missing backend, the line stays as it is today.
- The line claims nothing about its own obligation. The survey for V1 found why it must not: a failed termination check hides later failures. With only the measure added to `drain` in program 10, three more postconditions fail that the backend had not reported before. So "the backend reported no failure for this one" would be wrong in such a program.
- Cost: the text of every unresolved `prove` case changes. The recorded cases of the 8 unresolved programs and of the unresolved focused cases are recorded again and listed, as the rules of the plan ask.

### B. A fourth kind

A kind such as `held` for an obligation the backend checked and did not fail. A consumer of the JSON output could then count such lines. The cost is a fourth word every reader must learn, and it sits one letter of meaning away from `proved`. It also needs what A avoids: knowing which obligations the backend really checked, which a failed termination check hides.

### C. Proved by dependency

The tool would compute, for each obligation, the functions and refinement predicates it relies on, and report it proved when none of them failed. This gives the author the most. It also puts a new analysis into the trusted part of the tool: a missed dependency reports a conditional result as proved. Today's rule needs no such analysis, which is its strength.

## Decision and recommendation

- **A is decided and goes to task G1.** It changes no verdict, no exit code and no JSON kind, and it puts the list the study's author had to filter for on every line. Evidence: the counts above. Confidence: high. To reverse it, restore the old text and record the cases again.
- **B: recommended against.** It needs to know which obligations the backend checked, and the survey shows the report does not say.
- **C: recommended against for now.** It loosens the rule that a program is proved only as a whole and needs a soundness argument for the dependency analysis. It should wait until an author has shown that A is not enough.

The owner decided against both on 2026-12-28.
