# When the contract is the program

**Write the decision once. Keep independent checks for consequences.** The three [case tables](language-designs.md) already contain enough information to calculate the next step. Two of them still need a runtime to make that step safe.

The experiment reads those blocks verbatim. Its evaluator knows comparisons, variants, record copying and simultaneous updates. Only the scenario checks know what a withdrawal, transfer or payment should mean.

## What ran

| Case | Computed directly from the document | What the table cannot establish |
|---|---|---|
| Withdrawal | 13,130 inputs covering balances 0–100 and amounts 1–130. Successful results kept the ID and an added currency field. | Whether the author chose the correct boundary. |
| Transfer | Both serial orders gave one success and one rejection. An unrelated account stayed unchanged. | Whether the storage layer actually serializes the calls. |
| Payment recovery | Two workers both requested a send. Unknown status led to reconciliation. A confirmed receipt survived later observations in the modeled state. | Whether a receipt survives a real crash or the remote service deduplicates sends. |

## The most useful failure

Change the two withdrawal guards together.

```
when n >= a.balance => Insufficient
when n <  a.balance => Ok(a with balance = a.balance - n)
```

Every valid input still hits exactly one row. Both original examples still give the expected answer. Yet withdrawing 100 from 100 now fails. Changing only one guard can leave a gap or overlap, which the evaluator catches when a matching input is tried. Moving the boundary consistently evades that check.

Keep the independent example **“withdrawing the entire balance succeeds and leaves zero.”** It conveys a policy choice without another implementation. For a transfer, check total funds and the number of successes. For payments, count actual charges across retries.

## Where execution ends

The evaluator deliberately ignores the atomic modifier. The broken storage simulation let two calls read 100, then applied each call's changed entries without checking the snapshot. The ledger ended at (20, 80, 80). Both individual decisions were correct. A real adapter must commit against the state that justified the decision or retry the whole decision on fresh state.

A payment decision can request a send after durable admission. It cannot grant itself permission to retry. After a lost reply, a worker needs verified external evidence or must reconcile. The experiment supplies observations as inputs. It never contacts a service, writes a receipt or exercises a real restart.

## Design decision

| Burden | Who pays and why | Choice |
|---|---|---|
| Duplicate logic | Authors and reviewers would maintain a second body for each of three fully determined decisions. Accidental. | Omit all three bodies. Keep the existing tables. |
| Independent intent | Reviewers need at least one check that can disagree with the table. Essential. | Keep boundary examples and cross-operation properties. |
| Isolation and recovery | Runtime owners must validate snapshots and handle uncertain effects. Essential. | Keep these obligations explicit. No persistence layer in the experiment. |
| A second implementation mode | Language users would need another equivalence rule for optimized or underdetermined behavior. Uncertain. | Defer it. First try a case with multiple legal answers. |

This is a reversible design recommendation. No language syntax changed. The experiment demonstrates computation on trusted inputs, with no evidence yet of a reduction in human review time.

**Next test for the design author, at the December 26 review.** Ask for any matching index in [7, 7]. Can the author permit both 0 and 1 while rejecting every other answer without writing a search algorithm? If the table forces a tie-break, keep a place for relational contracts wherever the choice belongs to the implementation.
