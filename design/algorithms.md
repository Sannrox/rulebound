# How far do executable cases go?

Can one set of rules express a computation and still read like the promise a caller needs? The examples use finite integer sequences and directed graphs. Each block below is consumed by the experiment.

## Reuse decision

- **Job.** Evaluate recursive decisions on finite inputs, preserve input values and compare results with independent properties. Handle empty inputs, ties, cycles, deterministic order and bounded execution. No external writes, retries or credentials.
- **Verdict.** Generalize the existing case evaluator. Keep its unique hit check and pass it a restricted expression reader for calls, guards and sequence operations. The existing expression recognizer cannot nest calls. The reading test supplies the independent intent check.
- **Edge.** The disposable driver owns parsing, call counts and limits. Examples own the algorithms. No new runtime service, persistence, language commitment or package.
- **Search.** Checked the design, prior spike and adjacent projects for recursive case tables, functional breadth first traversal, executable specifications and recursive insertion sort. No other interpreter, adapter, queue, registry, dependency or project history supplied this behavior. Code, issue and package searches covered recursive insertion, traversal with a visited set and recursion depth.

## Prior art

| Candidate | Take | Adaptation |
|---|---|---|
| InsertionSort.lean, 56b0a1e4, Apache 2.0 | Pattern | Separate outer traversal from insertion and stop on ties. Use shrinking sequences instead of indexed swaps. A call budget catches runaway execution but cannot prove termination. |
| breadth_first_search.py, d95fe96a, BSD 3-clause | Pattern | Expand a vertex once. Compare marking it on discovery with the simpler rule of skipping duplicates on removal. Exclude depth limits and custom neighbor sorting. |

The earlier expression dispatch pattern still applies. No external code or dependencies are included.

## Search

Return **any** index containing the target, or Missing exactly when absent. Start at index zero. Indexing begins at zero, and guards short-circuit from left to right.

```cases
fn find(xs, target, i)
  when i == len(xs) => Missing
  when i < len(xs) and xs[i] == target => i
  when i < len(xs) and xs[i] != target => find(xs, target, i + 1)
```

## Sort

Return a nondecreasing sequence containing each input value the same number of times. Brackets construct immutable sequences. A slice from index one removes the first element.

```cases
fn sort(xs)
  when len(xs) == 0 => []
  when len(xs) > 0 => insert(xs[0], sort(xs[1:]))
```

```cases
fn insert(x, xs)
  when len(xs) == 0 => [x]
  when len(xs) > 0 and x <= xs[0] => [x] + xs
  when len(xs) > 0 and x > xs[0] => [xs[0]] + insert(x, xs[1:])
```

## Graph traversal

Return each reachable vertex once in breadth-first order. Start with the source in the queue and an empty visit sequence. Every vertex has an adjacency sequence, possibly empty. Neighbors enter the queue in their given order.

```cases
fn walk(graph, queue, seen)
  when len(queue) == 0 => seen
  when len(queue) > 0 and queue[0] in seen => walk(graph, queue[1:], seen)
  when len(queue) > 0 and queue[0] not in seen => walk(graph, queue[1:] + graph[queue[0]], seen + [queue[0]])
```

## Verdict — PARTIAL

**Use cases as function bodies. Let callers rely on properties that survive an algorithm change.** A reviewer can check that a returned index points to the target without tracing a search. Reviewing the traversal table alone requires reconstructing its queue invariant.

| Experiment | Observation | Independent check |
|---|---|---|
| Search | 1,092 combinations of sequences of length 0–5 and three targets | The result belongs to the set of matching indices, or is Missing when that set is empty. |
| Insertion sort | 364 sequences of length 0–5 over −1, 0, 1 | Adjacent pairs are ordered and value counts match. |
| Traversal | 512 directed graphs on three vertices, each from all three starts | Source first, direct neighbors next, remaining reachable vertices last. Includes self-loops and disconnected graphs. |

These are finite checks. The test driver also exercises repeated edges and a call limit. Run it from the project root with `python3 -B .tmp/spikes/cases/check_algorithms.py`.

### A legal answer can still be an accidental promise

Finding 7 in [7, 7] returns 0. Index 1 passes the independent check too. Replacing the scan with one that starts at the end would preserve the stated requirement while changing an observable result. A caller relying on 0 needs an explicit first-match guarantee. Keep the starting index private to the algorithm.

For sorting, the two checks are shorter than the recursive program and permit a different sorting strategy. For traversal, even the representation matters. A queue can grow on a cycle. Termination follows because a vertex expands only once, each expansion appends finitely many edges, and each step removes one queue entry.

### Where execution breaks

On 32 ascending integers the table invoked sort and insert 65 times in total. Descending order took 561 calls. These counts exclude the cost of copying sequences. A direct recursive evaluator also exhausted the host stack on a fully connected 16-vertex graph with self-loops.

Reusing the evaluation loop for direct tail calls fixed that traversal. The 32-vertex version took 1,026 calls, one per edge plus the source and the empty queue. A search through 2,000 misses completed in 2,001 calls. Sorting 1,000 ascending values still exhausted the host stack because nested calls must finish before insertion begins. The guard checks enforce exactly one match only on visited inputs. They establish neither termination nor resource safety.

## Complexity decision

| Priority | Burden and evidence | Decision |
|---|---|---|
| 1 | Callers should not need to read two recursive functions to know the sort guarantee. Essential for review. | Keep one implementation and two independent properties. No second reference sort. |
| 2 | One stack frame per queued edge is an accidental runtime cost. | Keep the local tail-call loop. It removes the observed traversal failure at the cost of distinguishing nested calls. |
| 3 | Authors must carry the cursor, queue and visited state. Their public visibility is accidental. | Keep helper state private in a future surface. No special syntax for graph traversal. |
| 4 | A general runtime would need bounded resources and efficient collections. Cost and demand remain uncertain. | Defer a compiler and collection library. The prototype copies slices, scans membership linearly and accepts trusted inputs only. |

No persistent state or deployment changed. The experiment is disposable. At the December 26 design review, the author can replace first-match search with last-match search in a blind reading exercise. Success means readers can tell whether the change is permitted without opening either body. If they cannot, the public contract needs work.

**Open question.** Can the same short property serve both as the caller's promise and as an independent check when the implementation changes?
