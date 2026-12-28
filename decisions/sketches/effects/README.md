# Reading test for 0.7

On 2026-12-27 eight fresh readers, two a round, each saw one sheet with the types and the signature and contract of `main` of five programs, or three in the last round. They saw no comments and no bodies, and were asked for every effect the host must perform. The [key](key.md) with 8 effects was written before the first answer. It lists what follows a decision, so asking the providers of program E before `main` runs is not in it.

| Round | Sheet | Found, each reader | Missed by both | Invented |
|---|---|---|---|---|
| Originals | [original](sheet_original.txt) | 6 of 8 | The export of 08, the saved rate of 10 | None |
| First version of the rule | [first rule](sheet_first_rule.txt) | 7 of 8 | The export, which was a variant of a type named `Answer` | None |
| Effects apart from answers | [rule](sheet_rule.txt) | 8 of 8 | None | None |
| Held-out programs | [held out](heldout/sheet.txt) | 6 of 6 | None | None |

- The rule changed after the first round: an effect needs a type apart from the answers. The third round had new readers.
- On the originals both readers suspected that a live rate must be saved and said no type shows it.
- The third round used the programs the rule was tuned on. Program C changed in more than the type: it also gained two clauses that name `result.effect`, and its type is called `Effect`. Programs B and D keep effects and answers in one type there, and their effects were found all the same.
- So the last round used three new programs. Their author knew the page on the host's part and not this test, and wrote the [key](heldout/key.md) before running them. No type is called `Effect`.
- After the third round the contracts of C and E were made stricter, so the sheet shows an older form of both.
- The prompts and answers were not kept, only the scores.
- The readers are language models, two a round. In the last round they were two different ones. So this shows that the types can carry the information, and not how often people would find it.
