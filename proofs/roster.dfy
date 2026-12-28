//@ function f_find(v_xs: seq<T_Shift>, v_i: int, v_j: int): (v_result: T_Verdict)
//@ call f_find: FindStep(v_xs, v_i, v_j)
//@ function f_main(v_xs: seq<T_Shift>): (v_result: T_Verdict)
//@ function f_clash(v_a: T_Shift, v_b: T_Shift): (v_result: bool)
//@ function f_free_of(v_s: T_Shift, v_xs: seq<T_Shift>, v_j: int): (v_result: bool)
//@ function f_rested(v_xs: seq<T_Shift>, v_i: int): (v_result: bool)
//@ function f_pairs_ok(v_xs: seq<T_Shift>, v_i: int, v_j: int): (v_result: bool)
//@ function f_calm_rows(v_xs: seq<T_Shift>, v_k: int, v_i: int): (v_result: bool)
//@ function f_quiet(v_xs: seq<T_Shift>, v_i: int, v_a: int, v_b: int): (v_result: bool)

// Proof hints for the roster scan. Every fact below is a checked lemma, nothing is assumed.
// The scan invariant of find is two facts: rows before i are calm, and row i is quiet up to j.
// The lemmas show that both survive each step of the scan.

// Every shift satisfies its refinement. This is the generated validity requirement on a roster.
ghost predicate Roster(xs: seq<T_Shift>)
{
  forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])
}

// A quiet range grows by one index when shift i does not clash with the shift at its end.
lemma QuietExtend(xs: seq<T_Shift>, i: int, a: int, b: int)
  requires Roster(xs)
  requires 0 <= i < |xs|
  requires 0 <= a <= b < |xs|
  requires f_quiet(xs, i, a, b)
  requires !f_clash(xs[i], xs[b])
  ensures f_quiet(xs, i, a, b + 1)
  decreases b - a
{
  if a < b {
    QuietExtend(xs, i, a + 1, b);
  }
}

// A range that is quiet up to the end of the roster says that shift i is free of the rest.
lemma QuietToEnd(xs: seq<T_Shift>, i: int, a: int)
  requires Roster(xs)
  requires 0 <= i < |xs|
  requires 0 <= a <= |xs|
  requires f_quiet(xs, i, a, |xs|)
  ensures f_free_of(xs[i], xs, a)
  decreases |xs| - a
{
  if a < |xs| {
    QuietToEnd(xs, i, a + 1);
  }
}

// Calm rows grow by one row when row i clashes with no later shift.
lemma CalmExtend(xs: seq<T_Shift>, k: int, i: int)
  requires Roster(xs)
  requires 0 <= k <= i < |xs|
  requires f_calm_rows(xs, k, i)
  requires f_free_of(xs[i], xs, i + 1)
  ensures f_calm_rows(xs, k, i + 1)
  decreases i - k
{
  if k < i {
    CalmExtend(xs, k + 1, i);
  }
}

// Establishes the preconditions of both recursive calls of find from its own preconditions.
// First ensures: the next column of the same row. Second ensures: the start of the next row.
lemma FindStep(xs: seq<T_Shift>, i: int, j: int)
  requires Roster(xs)
  requires 0 <= i < j <= |xs|
  requires f_calm_rows(xs, 0, i)
  requires f_quiet(xs, i, i + 1, j)
  ensures j < |xs| && !f_clash(xs[i], xs[j]) ==> f_quiet(xs, i, i + 1, j + 1)
  ensures j == |xs| && i + 2 <= |xs| ==>
    f_calm_rows(xs, 0, i + 1) && f_quiet(xs, i + 1, i + 2, i + 2)
{
  if j < |xs| {
    if !f_clash(xs[i], xs[j]) {
      QuietExtend(xs, i, i + 1, j);
    }
  } else if i + 2 <= |xs| {
    QuietToEnd(xs, i, i + 1);
    CalmExtend(xs, 0, i);
  }
}
