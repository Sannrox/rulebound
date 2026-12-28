// all(i in 0..len(xs) - 1, xs[i + 1] > 0) gets no trigger. Three ways to emit it, each with the
// same three uses: read the fact at one position, pass it to the tail, establish it for a
// literal. A is inline and warns. B names the test, which silences the warning. In both the
// first two uses fail. C is the same property with the bound variable read directly,
// all(i in 1..len(xs), xs[i] > 0), and all three uses prove.
ghost function a_tail_positive(v_xs: seq<int>): bool
{ forall v_i: int :: 0 <= v_i < |v_xs| - 1 ==> v_xs[v_i + 1] > 0 }
ghost function a_second(v_xs: seq<int>): (v_result: int)
  requires a_tail_positive(v_xs)
  requires |v_xs| >= 2
  ensures v_result > 0
{ v_xs[1] }
ghost function a_rest(v_xs: seq<int>): (v_result: bool)
  requires a_tail_positive(v_xs)
  requires |v_xs| >= 1
  ensures v_result
{ a_tail_positive(v_xs[1..]) }
ghost function a_lit(): (v_result: bool)
  ensures v_result
{ a_tail_positive([0, 1, 2]) }

ghost predicate q1(v_i: int, v_xs: seq<int>)
  requires 0 <= v_i < |v_xs| - 1
{ v_xs[v_i + 1] > 0 }
ghost function b_tail_positive(v_xs: seq<int>): bool
{ forall v_i: int :: 0 <= v_i < |v_xs| - 1 ==> q1(v_i, v_xs) }
ghost function b_second(v_xs: seq<int>): (v_result: int)
  requires b_tail_positive(v_xs)
  requires |v_xs| >= 2
  ensures v_result > 0
{ v_xs[1] }
ghost function b_rest(v_xs: seq<int>): (v_result: bool)
  requires b_tail_positive(v_xs)
  requires |v_xs| >= 1
  ensures v_result
{ b_tail_positive(v_xs[1..]) }
ghost function b_lit(): (v_result: bool)
  ensures v_result
{ b_tail_positive([0, 1, 2]) }

ghost function c_tail_positive(v_xs: seq<int>): bool
{ forall v_i: int :: 1 <= v_i < |v_xs| ==> v_xs[v_i] > 0 }
ghost function c_second(v_xs: seq<int>): (v_result: int)
  requires c_tail_positive(v_xs)
  requires |v_xs| >= 2
  ensures v_result > 0
{ v_xs[1] }
ghost function c_rest(v_xs: seq<int>): (v_result: bool)
  requires c_tail_positive(v_xs)
  requires |v_xs| >= 1
  ensures v_result
{ c_tail_positive(v_xs[1..]) }
ghost function c_lit(): (v_result: bool)
  ensures v_result
{ c_tail_positive([0, 1, 2]) }
