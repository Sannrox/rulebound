# Can the compiler check the case tables?
The [automation follow-up](automation.md) replaces the manual proof hints described below.

**Partially.** The checker verified the four recursive [case tables](algorithms.md) against handwritten guarantees. The most useful finding was a change that passed verification while breaking the intended traversal order.

## What passed

| Function | Checked for all finite inputs satisfying the preconditions | Still open |
|---|---|---|
| Search | Starting at a valid cursor, return a matching suffix index or report absence exactly when no match remains. | Which duplicate wins. |
| Insert | Inserting into sorted input preserves order and adds one occurrence of the given value. | Cost of copying. |
| Sort | The output is nondecreasing and contains exactly the input values with their original multiplicities. | Efficiency and stack safety. |
| Walk | Starting with a valid source and empty visit list in a finite graph with valid edges, visit exactly the reachable vertices once. | Breadth-first order. |

Each translated function must have exactly one applicable row, use valid indices, satisfy call preconditions and terminate mathematically. An input may be much larger than the interpreter can execute. No graph size or sequence length bound was used in the proofs.

## Two verified answers

Take the edges 0 → 1, 0 → 2 and 1 → 3. Appending neighbors to the queue produces **0, 1, 2, 3**. Prepending them produces **0, 1, 3, 2**. The second version visits a grandchild before a child. Both versions satisfy every written guarantee.

The graph proof uses two directions. The result includes the start and is closed under outgoing edges, so no reachable vertex is missing. It also lies inside every closed set containing the start, so it cannot add an unreachable vertex. Neither direction mentions distance.

The control run executed both orders and checked that eight other changes failed for the expected reasons. Dropping values, breaking order, claiming false absence and skipping neighbors failed postconditions. A gap and an overlap failed guard assertions. A stationary cursor failed termination. An unguarded read failed bounds checking.

## How much work was automatic?

The translator reads the same expressions as the interpreter. It binds every guard, asserts coverage and pairwise exclusion, then emits conditional expressions. It translates Missing to −1, outside the valid index range. The backend checks the emitted source. The translator itself is trusted.

I supplied the input types, contracts, termination measures and proof hints. Without the insertion contract, the verifier could not establish the sort guarantees. Without the checked identity that a nonempty sequence equals its head followed by its tail, both multiset proofs failed. Traversal required three additional checked facts about the queue and unseen vertices. The termination measure first shrinks the set of unseen vertices or, when that set stays fixed, shortens the queue.

## Run locally

From the project directory, with the local backend unpacked for this experiment, run

```sh
cd .tmp/spikes/cases
export BACKEND="$PWD/.local/backend"
python3 -B prove.py --emit
python3 -B prove.py
python3 -B controls.py
```

The clean run reported **7 verified, 0 errors** across the generated definitions. The backend is local and ignored by version control. On another machine set BACKEND to a compatible 4.11.0 executable instead. A timeout, unsupported expression or failed proof cannot establish a guarantee. A failed proof alone does not demonstrate a bug.

## Design decision

Keep cases executable and expose guarantees independently. Start with one translation path. Defer a separate prover and automatic inference. The author still pays for helper contracts and termination measures. The reviewer needs a way to see omitted behavior. The tool maintainer owns translation correctness and reproducibility.

The next experiment for the design author is to add nondecreasing distance from the source. Keep the original table unchanged and require the reordered table to fail. If two same-depth siblings can still swap, decide separately whether neighbor order is part of the promise. This is a local, reversible test for the December 26 review.

## Reuse decision

- **Job.** Given recursive rules and independent guarantees, check coverage, safety, termination and results for all valid inputs. Reject unsupported forms. Keep failures distinct from timeouts. No durable writes, network service or credentials.
- **Verdict.** Generalize the existing [algorithm experiment](algorithms.md). Reuse its extracted tables and expression parser. The execution driver samples inputs and cannot establish a universal property. Earlier integer queries lack induction.
- **Edge.** A local translator supplies typed signatures, proof annotations and negative controls. An external verifier checks the generated functions. Use isolated temporary files. No changes to the interpreter or proposed syntax.
- **Search.** Checked adjacent trees for inductive lemmas, verification condition generation, structural induction and symbolic execution. Checked project history, existing adapters and worker seams in the earlier inventory. No reusable proof backend. Code, package and issue searches covered recursive insertion, multiset equality, search invariants and slow verification.

## Prior art

| Candidate | Take | Adaptation |
|---|---|---|
| Verification CLI 4.11.0, revision fcb2042d, MIT | Depend for the experiment | Check generated source with the bundled solver. Keep a time limit and reject an inconclusive run. |
| Insertion sort integration example in that release | Pattern | Decompose ordering into adjacent comparisons. Use built-in multiset equality for duplicates instead of a separate counting lemma. |
| Binary search integration example in that release | Pattern | Separate a valid index from absence. Our scan needs no sorted input. Mathematical integers exclude machine overflow. |

The two examples share the backend license. No example code copied. The local tool was unpacked from a checksum-verified release without a global install.

The same translator covers traversal with sequence membership, a finite adjacency sequence and a measure based on unvisited vertices. The breadth-first integration example in the same suite uses an unprocessed set and separate distance invariants. Adopt the set measure and keep distance ordering outside this check.
