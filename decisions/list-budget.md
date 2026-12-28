# List growth and the step budget

B1 of the [0.4 plan](../roadmap/0.4-verification.md). Decided by the agent on 2026-12-21.

## Problem

`xs + xs` cost one step whatever the length of `xs`. A chain of 22 doublings built 4 million elements in 200 MB inside the budget of 100,000 steps. The budget is meant to end runaway programs before memory or time does. Found by the A2 review.

## Rule

A list costs one further step for every 16 elements (`LIST_GROUP` in `src/runtime.rs`):

- `+` and a slice, by the list they build;
- `==`, `!=`, `in`, `not in`, `ordered`, `multiset` and a call, by the lists they read;
- a host argument to `run`, by its length, charged before its shape is checked, so an argument the budget cannot pay for is refused at once.

A read also counts the records, variants and lists inside records and variants, and a long number inside a value as its length. A part that is shared counts as often as it occurs, since the read walks it that often. A plain field is free: a number, a Boolean or a variant without a payload. So a list of flat records costs its length, however wide they are. Checking a value against a type with refinements costs a step for every 16 lists, records and variants it enters.

Text is limited apart from the steps, since it is written after they are counted. A value inside a message takes at most 65,536 bytes and then ends in `...`. The verdict stays. An answer of `run` over 10,000,000 bytes ends with `resource limit reached` and exit code 3.

An operation on fewer than 16 elements costs what it cost before. No proof changes, since steps exist only at run time.

## Options

| Option | Effect | Verdict |
|---|---|---|
| A. Charge by length, one step per group | Growth ends in the budget. Short lists keep their counts | Chosen |
| B. A separate memory limit | A second limit to explain, and a count that depends on the host's value layout | Cut |
| C. Leave it | 200 MB from a 4 line program | Cut |

## Choosing the group

The group is the largest power of two for which every growth chain tried ends in the step budget within 64 MB and 2 seconds. At 16 the budget pays for 1.6 million elements, which the worst chain holds in 41 MB. At 32 it holds 79 MB.

Rechecked on 2026-12-21 with the release build: doubling from 8 elements ends in the budget at 28 MB in 0.02 s, and an eightfold chain at 35 MB in 0.01 s.

## Recorded cases

No recorded case changed: the replay against the cases from before the build differs only in the 30 cases R1 changed. 80 new `t.budget.*` cases cover each charged operation, with one that finishes within the budget and one that ends in it. Nine of them, `t.budget.shared.3` to `.11`, came with the fixes below. `t.budget.doubling.3` is the case that ends in the step budget where memory grew before.

## Review

An independent review on 2026-12-21 found that records and variants cost nothing while every read walked them in full. A record that holds one value twice, nested 26 deep, has 2^26 paths and is built in a few dozen steps. The fix found three more such walks: the check against refinements, the printed answer and the text of a failure. Measured with the release build:

| Program | Before | After |
|---|---|---|
| Calls only, depth 26 | 21.3 s | ends in the budget, 0.2 s, 3 MB |
| `e == e`, depth 28 | over 120 s | ends in the budget, 0.2 s, 3 MB |
| Refinement check without a predicate to run, depth 24 | 6.4 s | ends in the budget, 0.1 s, 3 MB |
| Printed answer, depth 26 | 12 s, 3.9 GB, 1.9 GB of text | resource limit, 3 MB |
| Printed answer of long numbers, depth 18 | 1.8 s, 1 GB, 520 MB of text | resource limit, 3 MB |
| Failed `ensures`, depth 26 | 10.7 s, 5.8 GB, 1.9 GB of text | same verdict, 3 MB, 66 KB of text |

A second review on 2026-12-26 found, and the build then fixed:

- Counting every field ended reasonable programs. A fold over 500 records of 20 fields ran out of steps. Now a plain field is free and the fold costs what it did before.
- The text limit held for each value and counted values, not bytes. A name of 1000 characters gave 262 MB. Now bytes are counted.
- `xs != []` walked the whole of a long list for nothing, 5.3 s in a loop. Now 0.03 s.
- A cut multiset could hide its cut in the middle. The cut entry now comes last.
- `emit` and `prove` asked every level of a type again for each use, 8.6 s at depth 26. Now each type is asked once.

No case from before B1 changed. Two boundary cases of B1 itself, `t.budget.inside.5` and `.6`, moved their input by one element, the list in the record they read.

## Known limits

Some costs grow with the size of the source and are not charged: plain fields a read walks, copying a record in `with`, the length of names, and `+` on long numbers. It takes a record of 1000 fields, names of 5000 characters or a literal of 100,000 digits to pass 2 seconds or 64 MB. Generated inputs for six nested types of 12 fields take 19 s, all inputs together.

## How to reverse

Set `LIST_GROUP` so high that no list reaches it, or remove the calls of `spend_elements` and its callers `build`, `spend_read` and `spend_compared`. No program depends on the charge except by finishing sooner.
