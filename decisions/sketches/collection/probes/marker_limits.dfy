ghost predicate Counted(i: int) { true }
// any over a range, test true by a witness the tool does not know: no hand-placed marker instance
ghost function f_any_nomark(v_n: int, v_m: int): (v_result: bool)
  requires v_n > 0 && v_m == 0
  ensures v_result
{
  (exists i {:trigger Counted(i)} :: 0 <= i < v_n && i + i == v_m)
}
// all(i in 0..len(xs) - 1, xs[i + 1] > 0) with the marker: the three uses of unused_fact.dfy
ghost function m_tail_positive(v_xs: seq<int>): bool
{ forall v_i: int {:trigger Counted(v_i)} :: 0 <= v_i < |v_xs| - 1 ==> v_xs[v_i + 1] > 0 }
ghost function m_second(v_xs: seq<int>): (v_result: int)
  requires m_tail_positive(v_xs)
  requires |v_xs| >= 2
  ensures v_result > 0
{ v_xs[1] }
ghost function m_rest(v_xs: seq<int>): (v_result: bool)
  requires m_tail_positive(v_xs)
  requires |v_xs| >= 1
  ensures v_result
{ m_tail_positive(v_xs[1..]) }
ghost function m_lit(): (v_result: bool)
  ensures v_result
{ m_tail_positive([0, 1, 2]) }
// a caller that must establish the test as a precondition: all(i in 0..n, i < m) from n <= m
ghost function callee(v_n: int, v_m: int): bool
  requires (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
{ true }
ghost function caller(v_n: int, v_m: int): bool
  requires v_n <= v_m
{ callee(v_n, v_m) }
// an ensures that restates the same test from the same requires
ghost function pass(v_n: int, v_m: int): (r: bool)
  requires (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
  ensures (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
{ true }
// weaker range from stronger: all(i in 0..n, i != x) gives all(i in 0..n-1, i != x)
ghost function narrower(v_n: int, v_x: int): (r: bool)
  requires (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i != v_x)
  ensures (forall i {:trigger Counted(i)} :: 0 <= i < v_n - 1 ==> i != v_x)
{ true }
