# How much proof work can the compiler absorb?
**The four existing case tables verify without per-function termination annotations or handwritten intermediate assertions in the translator.** The public guarantees, helper contracts, types and definitions of properties still come from a person. The checker knows only these four signatures.

## What changed

| Run | Outcome |
|---|---|
| Original manual annotations | 7 verified, 0 errors |
| Remove termination annotations, retain original hints | 5 verified. Search and traversal lack a termination argument. |
| Remove manual hints too, enable inference | 7 verified, 0 errors |
| Disable inference on the correct program | Proof incomplete. No failure in 3,437 small executions. |
| Change one rule at a time | All eight incorrect versions failed verification and each produced a repeatable example. |

The counts refer to generated verification tasks, including helper definitions. They do not measure reviewer time or prove the translator correct.

## Where the suggestions come from

The inference pass recognizes expression shapes. The backend checks every proposed fact as an assertion. It can reject a bad suggestion.

- **Insertion and sorting.** The backend already understands shrinking sequence arguments. When a table uses both the head and the tail, propose the identity that reconstructs a nonempty sequence from them.
- **Search.** When a recursive call advances an index used to read a sequence, try the length minus that index. Adding zero matches the pattern but fails the check.
- **Traversal.** When a queue head indexes another sequence and is tested for absence from a visited collection, try the unseen set followed by queue length. Propose facts about head membership and the tail. This heuristic relies on the existing definition of unseen indices. It can miss equivalent spellings and is not a general termination algorithm.

## What the reviewer sees

| Broken rule | Replayed call | Observation |
|---|---|---|
| Drops values | `sort([-1])` | Returned an empty sequence |
| Appends smaller value | `insert(-1, [0])` | Returned [0, -1] |
| Reports false absence | `find([-1], -1, 0)` | Missed index 0 |
| Leaves a gap | `insert(-1, [-1])` | No matching row |
| Overlaps | `insert(-1, [0])` | Two matching rows |
| Stops advancing | `find([-1], 0, 0)` | Identical tail call repeated |
| Reads past the end | `find([], -1, 0)` | Invalid index |
| Skips neighbors | `walk([[1], []], [0], [])` | Omitted vertex 1 |

The replay driver independently enumerates sequences of length 0–4 over three values and directed graphs with 1–3 vertices. It checks valid cursors, sorted insertion inputs and single-source starts. It runs each candidate failure twice. A repeated state in a deterministic tail-call chain establishes a cycle. Exhausting the call budget does not.

A witness demonstrates an actual failure of a sampled property. It need not explain the exact proof obligation that failed. The property checks are handwritten and can drift from the contracts. Breadth-first ordering remains outside the proof. The two visit orders from the earlier experiment still pass.

## Run locally

From the project directory, with the local backend described in the [proof experiment](proofs.md), run

```sh
cd .tmp/spikes/cases
python3 -B prove.py --emit
python3 -B prove.py
python3 -B controls.py
```

## Decision

Keep inference behind the verifier. Four manual progress annotations disappear from these examples, while maintainers now own two additional recognition patterns and sequence facts. Keep the bounded search local to failures. It adds no service or background work. Removing the suggestions restores backend defaults and leaves the source programs intact.

The largest remaining cost is writing properties twice. At the December 26 design review, the author can try deriving a replay check from the same ordering guarantee used for verification. Keep the independent examples as controls. Can the checker reject the wrong-order mutation with only one definition of ordering?

## Reuse decision

- **Job.** Given recursive case tables, suggest progress measures and intermediate facts, check every suggestion, and reproduce failed guarantees on small inputs. Keep runs deterministic, bounded, isolated and read-only. Distinguish tool failure, lack of proof and concrete failure.
- **Verdict.** Generalize the existing translator and scenario driver. Reuse expression trees for inference, the backend for validation and the evaluator for replay. The existing controls provide mutations and the earlier proofs provide the baseline. Their fixed annotations cannot adapt to changed expressions.
- **Edge.** Keep syntax recognition, generated assertions, the local failure search and replay driver in the disposable experiment. No persistent service, credentials, worker or changes to the language.
- **Search.** Checked adjacent projects for termination measures, inferred decreases, replay counterexamples and ranking function synthesis. Revisited the project inventory in the prior review. No other adapter or history provides this. External code, package and issue searches covered default decreases, incomplete counterexamples and minimized replay.

## Prior art

| Candidate | Take | Adaptation |
|---|---|---|
| InferDecreasesClause.cs, fcb2042d, MIT | Depend via the existing verifier | Let ordered parameters handle straightforward recursion. Increasing cursors and growing queues need more information. |
| core.py, 446ed4f0, MPL 2.0 | Pattern | Replay the failing input before reporting it. Enumerate small cases in size order instead of storing serialized examples. No new dependency. |

No implementation was copied. The [manual proof report](proofs.md) records the original measurements.
