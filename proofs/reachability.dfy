//@ function f_indices(v_xs: seq<int>, v_n: int): (v_result: bool)
//@ ensures f_indices: v_result <==> (forall x :: x in v_xs ==> 0 <= x < v_n)
//@ call f_indices: HeadTail(v_xs)
//@ function f_valid(v_rows: seq<seq<int>>, v_n: int): (v_result: bool)
//@ ensures f_valid: v_result <==> (forall i :: 0 <= i < |v_rows| ==> f_indices(v_rows[i], v_n))
//@ function f_unique(v_xs: seq<int>): (v_result: bool)
//@ ensures f_unique: v_result <==> Distinct(v_xs)
//@ function f_list_in(v_xs: seq<int>, v_ys: seq<int>): (v_result: bool)
//@ ensures f_list_in: v_result <==> (forall x :: x in v_xs ==> x in v_ys)
//@ call f_list_in: SubsetStep(v_xs, v_ys)
//@ function f_all_reachable(v_graph: seq<seq<int>>, v_start: int, v_xs: seq<int>): (v_result: bool)
//@ ensures f_all_reachable: v_result <==> (forall x :: x in v_xs ==> f_reaches(v_graph, [v_start], x, |v_graph|))
//@ call f_all_reachable: HeadTail(v_xs)
//@ function f_neighbors_covered(v_graph: seq<seq<int>>, v_seen: seq<int>, v_discovered: seq<int>): (v_result: bool)
//@ ensures f_neighbors_covered: v_result <==> (forall u :: u in v_seen ==> f_list_in(v_graph[u], v_discovered))
//@ function f_reaches(v_graph: seq<seq<int>>, v_candidates: seq<int>, v_target: int, v_fuel: int): (v_result: bool)
//@ function f_exact(v_graph: seq<seq<int>>, v_start: int, v_visited: seq<int>, v_n: int): (v_result: bool)
//@ ensures f_exact: v_result <==> (forall v :: 0 <= v < v_n ==> ((v in v_visited) <==> f_reaches(v_graph, [v_start], v, |v_graph|)))
//@ function f_main(v_graph: seq<seq<int>>, v_start: int): (v_result: seq<int>)
//@ function f_walk(v_graph: seq<seq<int>>, v_queue: seq<int>, v_seen: seq<int>, v_start: int): (v_result: seq<int>)
//@ decreases f_walk: |v_graph| - |v_seen|, |v_queue|
//@ call f_walk: WalkStep(v_graph, v_queue, v_seen, v_start)

// Proof hints. Every fact below is a checked lemma, nothing is assumed.

// No element occurs twice.
ghost predicate Distinct(p: seq<int>)
{
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

// A nonempty walk through the graph that follows edges and stays on node indices.
ghost predicate IsPath(graph: seq<seq<int>>, p: seq<int>)
{
  |p| > 0
  && (forall i :: 0 <= i < |p| ==> 0 <= p[i] < |graph|)
  && (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in graph[p[i]])
}

// A distinct list of indices below n has at most n entries.
lemma Pigeonhole(xs: seq<int>, n: int)
  requires n >= 0
  requires Distinct(xs)
  requires forall x :: x in xs ==> 0 <= x < n
  ensures |xs| <= n
  decreases n
{
  if n == 0 {
    if |xs| > 0 {
      assert xs[0] in xs;
    }
  } else if n - 1 !in xs {
    Pigeonhole(xs, n - 1);
  } else {
    var k :| 0 <= k < |xs| && xs[k] == n - 1;
    var ys := xs[..k] + xs[k + 1..];
    assert forall i :: 0 <= i < |ys| ==> ys[i] == (if i < k then xs[i] else xs[i + 1]);
    forall i, j | 0 <= i < j < |ys|
      ensures ys[i] != ys[j]
    {
      var oi := if i < k then i else i + 1;
      var oj := if j < k then j else j + 1;
      assert oi < oj;
    }
    forall y | y in ys
      ensures 0 <= y < n - 1
    {
      var i :| 0 <= i < |ys| && ys[i] == y;
      var oi := if i < k then i else i + 1;
      assert xs[oi] == y && oi != k;
      assert xs[oi] in xs;
      if oi < k {
        assert xs[oi] != xs[k];
      } else {
        assert xs[k] != xs[oi];
      }
    }
    Pigeonhole(ys, n - 1);
  }
}

// Membership in a nonempty list splits into its head and its tail.
lemma HeadTail(xs: seq<int>)
  ensures |xs| > 0 ==> xs[0] in xs
  ensures |xs| > 0 ==> forall x :: x in xs <==> (x == xs[0] || x in xs[1..])
{
  if |xs| > 0 {
    assert xs == [xs[0]] + xs[1..];
  }
}

// Containment of a nonempty list splits into its head and its tail.
lemma SubsetStep(xs: seq<int>, ys: seq<int>)
  ensures |xs| > 0 ==>
    ((forall x :: x in xs ==> x in ys) <==> (xs[0] in ys && forall x :: x in xs[1..] ==> x in ys))
{
  HeadTail(xs);
}

// A bounded reach yields a concrete path of at most fuel nodes.
lemma ReachesToPath(graph: seq<seq<int>>, cands: seq<int>, t: int, fuel: int) returns (p: seq<int>)
  requires f_valid(graph, |graph|)
  requires f_indices(cands, |graph|)
  requires fuel >= 0
  requires f_reaches(graph, cands, t, fuel)
  ensures IsPath(graph, p) && p[0] in cands && p[|p| - 1] == t && |p| <= fuel
  decreases fuel, |cands|
{
  assert cands[0] in cands;
  if cands[0] == t {
    p := [t];
  } else if f_reaches(graph, graph[cands[0]], t, fuel - 1) {
    assert f_indices(graph[cands[0]], |graph|);
    var q := ReachesToPath(graph, graph[cands[0]], t, fuel - 1);
    p := [cands[0]] + q;
    assert p[1..] == q;
  } else {
    p := ReachesToPath(graph, cands[1..], t, fuel);
  }
}

// A path of at most fuel nodes from a candidate gives a bounded reach.
lemma PathToReaches(graph: seq<seq<int>>, cands: seq<int>, p: seq<int>, fuel: int)
  requires f_valid(graph, |graph|)
  requires f_indices(cands, |graph|)
  requires IsPath(graph, p) && p[0] in cands && |p| <= fuel
  ensures f_reaches(graph, cands, p[|p| - 1], fuel)
  decreases fuel, |cands|
{
  if cands[0] == p[0] {
    if |p| > 1 {
      assert f_indices(graph[p[0]], |graph|);
      assert p[1] in graph[p[0]];
      PathToReaches(graph, graph[p[0]], p[1..], fuel - 1);
    }
  } else {
    assert cands == [cands[0]] + cands[1..];
    PathToReaches(graph, cands[1..], p, fuel);
  }
}

// Erasing cycles keeps the endpoints and yields a path without repeated nodes.
lemma ShortenPath(graph: seq<seq<int>>, p: seq<int>) returns (q: seq<int>)
  requires IsPath(graph, p)
  ensures IsPath(graph, q) && Distinct(q) && q[0] == p[0] && q[|q| - 1] == p[|p| - 1]
  decreases |p|
{
  if Distinct(p) {
    q := p;
  } else {
    var i, j :| 0 <= i < j < |p| && p[i] == p[j];
    var r := p[..i] + p[j..];
    assert forall k :: 0 <= k < |r| ==> r[k] == (if k < i then p[k] else p[k - i + j]);
    forall k | 0 <= k < |r| - 1
      ensures r[k + 1] in graph[r[k]]
    {
      if k + 1 < i {
      } else if k + 1 == i {
        assert r[k + 1] == p[i];
      } else {
        assert r[k] == p[k - i + j] && r[k + 1] == p[k + 1 - i + j];
      }
    }
    q := ShortenPath(graph, r);
  }
}

// One more edge after a node reachable within |graph| nodes stays reachable within |graph| nodes.
lemma ExtendReach(graph: seq<seq<int>>, start: int, u: int, w: int)
  requires f_valid(graph, |graph|)
  requires 0 <= start < |graph|
  requires 0 <= u < |graph|
  requires f_reaches(graph, [start], u, |graph|)
  requires w in graph[u]
  ensures f_reaches(graph, [start], w, |graph|)
{
  var p := ReachesToPath(graph, [start], u, |graph|);
  assert f_indices(graph[u], |graph|);
  var p2 := p + [w];
  assert IsPath(graph, p2) by {
    forall i | 0 <= i < |p2| - 1
      ensures p2[i + 1] in graph[p2[i]]
    {
      if i < |p| - 1 {
        assert p2[i] == p[i] && p2[i + 1] == p[i + 1];
      }
    }
  }
  var q := ShortenPath(graph, p2);
  forall x | x in q
    ensures 0 <= x < |graph|
  {
    var i :| 0 <= i < |q| && q[i] == x;
  }
  Pigeonhole(q, |graph|);
  PathToReaches(graph, [start], q, |graph|);
}

// Nothing outside a set closed under edges is reachable from inside it.
lemma Closed(graph: seq<seq<int>>, cands: seq<int>, t: int, fuel: int, s: seq<int>)
  requires f_valid(graph, |graph|)
  requires f_indices(cands, |graph|)
  requires fuel >= 0
  requires forall c :: c in cands ==> c in s
  requires forall u :: u in s ==> 0 <= u < |graph| && forall w :: w in graph[u] ==> w in s
  requires f_reaches(graph, cands, t, fuel)
  ensures t in s
  decreases fuel, |cands|
{
  assert cands[0] in cands;
  if cands[0] == t {
  } else if f_reaches(graph, graph[cands[0]], t, fuel - 1) {
    assert f_indices(graph[cands[0]], |graph|);
    Closed(graph, graph[cands[0]], t, fuel - 1, s);
  } else {
    Closed(graph, cands[1..], t, fuel, s);
  }
}

// Establishes, for each row of walk, the preconditions of its recursive call or the result contract.
lemma WalkStep(graph: seq<seq<int>>, queue: seq<int>, seen: seq<int>, start: int)
  requires f_valid(graph, |graph|)
  requires 0 <= start < |graph|
  requires f_indices(queue, |graph|)
  requires f_indices(seen, |graph|)
  requires f_unique(seen)
  requires f_all_reachable(graph, start, queue)
  requires f_all_reachable(graph, start, seen)
  requires start in seen || start in queue
  requires f_indices(seen + queue, |graph|)
  requires f_neighbors_covered(graph, seen, seen + queue)
  ensures |queue| == 0 ==> f_exact(graph, start, seen, |graph|)
  ensures |queue| > 0 && queue[0] in seen ==>
    f_indices(queue[1..], |graph|)
    && f_all_reachable(graph, start, queue[1..])
    && (start in seen || start in queue[1..])
    && f_indices(seen + queue[1..], |graph|)
    && f_neighbors_covered(graph, seen, seen + queue[1..])
  ensures |queue| > 0 && queue[0] !in seen ==>
    |seen| + 1 <= |graph|
    && f_indices(queue[1..] + graph[queue[0]], |graph|)
    && f_indices(seen + [queue[0]], |graph|)
    && f_unique(seen + [queue[0]])
    && f_all_reachable(graph, start, queue[1..] + graph[queue[0]])
    && f_all_reachable(graph, start, seen + [queue[0]])
    && (start in seen + [queue[0]] || start in queue[1..] + graph[queue[0]])
    && f_indices((seen + [queue[0]]) + (queue[1..] + graph[queue[0]]), |graph|)
    && f_neighbors_covered(graph, seen + [queue[0]], (seen + [queue[0]]) + (queue[1..] + graph[queue[0]]))
{
  if |queue| == 0 {
    assert seen + queue == seen;
    forall v | 0 <= v < |graph| && f_reaches(graph, [start], v, |graph|)
      ensures v in seen
    {
      Closed(graph, [start], v, |graph|, seen);
    }
  } else if queue[0] in seen {
    assert queue == [queue[0]] + queue[1..];
  } else {
    var q0 := queue[0];
    assert queue == [q0] + queue[1..];
    assert f_indices(graph[q0], |graph|);
    var seen2 := seen + [q0];
    assert Distinct(seen2) by {
      forall i, j | 0 <= i < j < |seen2|
        ensures seen2[i] != seen2[j]
      {
        if j == |seen| {
          assert seen2[i] == seen[i];
          assert seen[i] in seen;
        }
      }
    }
    Pigeonhole(seen2, |graph|);
    forall w | w in graph[q0]
      ensures f_reaches(graph, [start], w, |graph|)
    {
      ExtendReach(graph, start, q0, w);
    }
  }
}
