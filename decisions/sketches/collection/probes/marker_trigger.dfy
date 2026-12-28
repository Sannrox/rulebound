ghost predicate Counted(i: int) { true }

// Goal: prove a range test that has no natural trigger.
ghost function f_below(v_n: int, v_m: int): (v_result: bool)
  requires v_n <= v_m
  ensures v_result
{
  (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
}

// Hypothesis: use such a fact. Needs an instance at 3.
ghost function f_use(v_n: int, v_m: int): (v_result: bool)
  requires (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
  requires v_n > 3
  ensures v_result
{
  3 < v_m
}

// Hypothesis with the marker placed in the antecedent and asserted at the use.
ghost function f_use2(v_n: int, v_m: int): (v_result: bool)
  requires (forall i {:trigger Counted(i)} :: 0 <= i < v_n ==> i < v_m)
  requires v_n > 3
  ensures v_result
{
  assert Counted(3);
  3 < v_m
}

// any over a range
ghost function f_any(v_n: int, v_m: int): (v_result: bool)
  requires v_n > 0 && v_m == 0
  ensures v_result
{
  assert Counted(0);
  (exists i {:trigger Counted(i)} :: 0 <= i < v_n && i + i == v_m)
}
