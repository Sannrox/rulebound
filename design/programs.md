# Six complete programs in draft 0.1

Each block stands alone and has a typed `main`. The examples specify expected results. These sources run in the local checked interpreter as the files under examples and follow the [language draft](specification.md). They have no hidden imports or external calls. Host obligations are described outside the code.

## Withdrawal

A record update preserves identity. The boundary examples distinguish an exact withdrawal from an overdraft. Zero is outside the input type.

```
type Cents = Int where self >= 0
type Amount = Int where self > 0
type Account = { id: Int, balance: Cents }
type Outcome = Ok(Account) | Insufficient

fn main(a: Account, n: Amount) -> Outcome
  ensures (result == Insufficient) == (n > a.balance)
  ensures n <= a.balance implies result == Ok(a with balance = a.balance - n)
  when n > a.balance => Insufficient
  when n <= a.balance => Ok(a with balance = a.balance - n)

example main(Account { id = 42, balance = 100 }, 100) == Ok(Account { id = 42, balance = 0 })
example main(Account { id = 42, balance = 100 }, 101) == Insufficient
```

This repeats the success expression. The duplication buys an explicit identity guarantee even if the body changes. A shared error in both clauses still needs an independent example.

## Transfer

The host supplies a snapshot of two distinct accounts and commits both replacement balances together. A rejection proposes no writes. The total is checked independently of the actual debit and credit.

```
type Cents = Int where self >= 0
type Amount = Int where self > 0
type Pair = { debit: Cents, credit: Cents }
type Outcome = Moved(Pair) | Insufficient

fn conserved(before: Pair, outcome: Outcome) -> Bool
  match outcome
    Insufficient => true
    Moved(after) => before.debit + before.credit == after.debit + after.credit

fn main(p: Pair, n: Amount) -> Outcome
  ensures conserved(p, result)
  ensures (result == Insufficient) == (p.debit < n)
  when p.debit < n => Insufficient
  when p.debit >= n => Moved(Pair { debit = p.debit - n, credit = p.credit + n })

example main(Pair { debit = 100, credit = 0 }, 80) == Moved(Pair { debit = 20, credit = 80 })
example main(Pair { debit = 20, credit = 0 }, 80) == Insufficient
```

The examples show two successive attempts against the same source and different recipients. Two workers reading the original 100 can both propose success. Only one can commit against that version. The other must read again. Conservation by itself would permit transferring the wrong amount.

## Sort

The caller sees the two properties that matter even if a future implementation drops insertion sort.

```
fn main(xs: List<Int>) -> List<Int>
  ensures ordered(result)
  ensures multiset(result) == multiset(xs)
  when len(xs) == 0 => []
  when len(xs) > 0 => insert(xs[0], main(xs[1:]))

fn insert(x: Int, xs: List<Int>) -> List<Int>
  requires ordered(xs)
  ensures ordered(result)
  ensures multiset(result) == multiset([x] + xs)
  when len(xs) == 0 => [x]
  when len(xs) > 0 and x <= xs[0] => [x] + xs
  when len(xs) > 0 and x > xs[0] => [xs[0]] + insert(x, xs[1:])

example main([]) == []
example main([3, -1, 3, 0]) == [-1, 0, 3, 3]
```

## Search

The cursor is private. The public contract allows either matching index for duplicates. A helper checks the result without extracting a payload from the wrong variant.

```
type Position = Found(Int) | Missing

fn valid(xs: List<Int>, target: Int, start: Int, p: Position) -> Bool
  requires 0 <= start and start <= len(xs)
  match p
    Missing => target not in xs[start:]
    Found(i) => start <= i and i < len(xs) and xs[i] == target

fn main(xs: List<Int>, target: Int) -> Position
  ensures valid(xs, target, 0, result)
  when true => scan(xs, target, 0)

fn scan(xs: List<Int>, target: Int, i: Int) -> Position
  requires 0 <= i and i <= len(xs)
  ensures valid(xs, target, i, result)
  when i == len(xs) => Missing
  when i < len(xs) and xs[i] == target => Found(i)
  when i < len(xs) and xs[i] != target => scan(xs, target, i + 1)

example main([], 7) == Missing
example main([4, 7], 7) == Found(1)
example valid([7, 7], 7, 0, main([7, 7], 7))
```

## Graph traversal

A graph is a list of neighbor lists indexed from zero. The public guarantee uses a separate path test. A shortest path in a finite graph never needs a repeated vertex. Starting with a budget of one visit per vertex therefore covers every reachable target. This checks membership independently of queue order. It may explore exponentially many paths. The implementation uses a queue. The walk helper carries the start vertex so each recursive call can express the traversal invariant directly in its contract.

```
fn indices(xs: List<Int>, n: Int) -> Bool
  when len(xs) == 0 => true
  when len(xs) > 0 => 0 <= xs[0] and xs[0] < n and indices(xs[1:], n)

fn valid(rows: List<List<Int>>, n: Int) -> Bool
  when len(rows) == 0 => true
  when len(rows) > 0 => indices(rows[0], n) and valid(rows[1:], n)

fn unique(xs: List<Int>) -> Bool
  when len(xs) == 0 => true
  when len(xs) > 0 => not (xs[0] in xs[1:]) and unique(xs[1:])

fn list_in(xs: List<Int>, ys: List<Int>) -> Bool
  when len(xs) == 0 => true
  when len(xs) > 0 => xs[0] in ys and list_in(xs[1:], ys)

fn all_reachable(graph: List<List<Int>>, start: Int, xs: List<Int>) -> Bool
  requires valid(graph, len(graph))
  requires 0 <= start and start < len(graph)
  requires indices(xs, len(graph))
  when len(xs) == 0 => true
  when len(xs) > 0 => reaches(graph, [start], xs[0], len(graph)) and all_reachable(graph, start, xs[1:])

fn neighbors_covered(graph: List<List<Int>>, seen: List<Int>, discovered: List<Int>) -> Bool
  requires valid(graph, len(graph))
  requires indices(seen, len(graph))
  requires indices(discovered, len(graph))
  when len(seen) == 0 => true
  when len(seen) > 0 => list_in(graph[seen[0]], discovered) and neighbors_covered(graph, seen[1:], discovered)

fn reaches(graph: List<List<Int>>, candidates: List<Int>, target: Int, fuel: Int) -> Bool
  requires valid(graph, len(graph))
  requires indices(candidates, len(graph))
  requires fuel >= 0
  when fuel == 0 or len(candidates) == 0 => false
  when fuel > 0 and len(candidates) > 0 => candidates[0] == target
    or reaches(graph, graph[candidates[0]], target, fuel - 1)
    or reaches(graph, candidates[1:], target, fuel)

fn exact(graph: List<List<Int>>, start: Int, visited: List<Int>, n: Int) -> Bool
  requires valid(graph, len(graph))
  requires 0 <= start and start < len(graph)
  requires 0 <= n and n <= len(graph)
  when n == 0 => true
  when n > 0 => ((n - 1 in visited) == reaches(graph, [start], n - 1, len(graph)))
    and exact(graph, start, visited, n - 1)

fn main(graph: List<List<Int>>, start: Int) -> List<Int>
  requires 0 <= start and start < len(graph)
  requires valid(graph, len(graph))
  ensures unique(result)
  ensures indices(result, len(graph))
  ensures exact(graph, start, result, len(graph))
  when true => walk(graph, [start], [], start)

fn walk(graph: List<List<Int>>, queue: List<Int>, seen: List<Int>, start: Int) -> List<Int>
  requires valid(graph, len(graph))
  requires 0 <= start and start < len(graph)
  requires indices(queue, len(graph))
  requires indices(seen, len(graph))
  requires unique(seen)
  requires all_reachable(graph, start, queue)
  requires all_reachable(graph, start, seen)
  requires start in seen or start in queue
  requires neighbors_covered(graph, seen, seen + queue)
  ensures unique(result)
  ensures indices(result, len(graph))
  ensures exact(graph, start, result, len(graph))
  when len(queue) == 0 => seen
  when len(queue) > 0 and queue[0] in seen => walk(graph, queue[1:], seen, start)
  when len(queue) > 0 and queue[0] not in seen => walk(graph, queue[1:] + graph[queue[0]], seen + [queue[0]], start)

example main([[1, 2], [3], [], [0]], 0) == [0, 1, 2, 3]
example main([[0], []], 0) == [0]
```

The walk precondition captures a traversal loop invariant. Every vertex in seen and queue is reachable from start. Start is discovered. Every neighbor of a seen vertex appears in seen or queue. The discovered set stays fixed while seen is scanned, so back edges to already discovered vertices are covered.

At the initial call from main, all conditions hold by inspection. On each recursive branch, the invariant is preserved by logical argument. In the skip branch, queue[0] is already in seen. Removing it from queue cannot expose an uncovered neighbor. In the discovery branch, queue[0] moves to seen and its neighbors join queue. This maintains coverage and reachability.

When queue empties, the invariant implies that seen contains start and is closed under neighbors. By the definitions of exact and reaches, this entails exact. The machine has not verified that the invariant is preserved on either branch. It has also not verified that the empty-queue conclusion follows.

## Payment recovery

The host has already durably bound an ID to an amount. It supplies the current status for that request and a verified observation. A decision to send reuses the request. A decision to save a receipt requires a version-checked durable write before acknowledging success.

```
type Amount = Int where self > 0
type Request = { id: Int, amount: Amount }
type Status = Pending | Paid(Int)
type Observation = Confirmed(Int) | Safe | Unknown
type Decision = Send(Request) | Save(Int) | Return(Int) | Reconcile

fn main(q: Request, p: Status, observation: Observation) -> Decision
  ensures p == Pending and observation == Unknown implies result == Reconcile
  ensures p == Pending and observation == Safe implies result == Send(q)
  match p, observation
    Paid(r), _ => Return(r)
    Pending, Confirmed(r) => Save(r)
    Pending, Safe => Send(q)
    Pending, Unknown => Reconcile

example main(Request { id = 7, amount = 500 }, Pending, Safe) == Send(Request { id = 7, amount = 500 })
example main(Request { id = 7, amount = 500 }, Pending, Unknown) == Reconcile
example main(Request { id = 7, amount = 500 }, Pending, Confirmed(9)) == Save(9)
example main(Request { id = 7, amount = 500 }, Paid(9), Safe) == Return(9)
```

A worker can die after the service accepts the charge. The host may supply Safe only if the service enforces one charge for the same key across concurrent and delayed deliveries. Otherwise supply Unknown and reconcile. Receipt identity must match the request. Neither the type of the observation nor the decision can prove these external facts.

## Validation scope

All 15 expected outcomes agreed with the earlier interpreter after mapping the inputs and results to its notation. The comparison used the two-account ledger for transfer and mapped a newly recorded receipt to Save. A separate transcription of the bounded path test agreed with the interpreter's visited set for all 512 directed three-vertex graphs from each of three starting vertices. These checks cover behavior on those inputs. The checked interpreter now parses and checks the sources directly, and generated checks passed for all 7 example programs. This is not universal formal proof. A program with no valid generated inputs is reported unresolved.
