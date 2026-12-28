// A list parameter whose elements carry a refinement, read at a bound position by a test that
// calls a function with a refined parameter. This is all(line in lines, width(line) <= w)
// inside a function body. A and B fail, C and D prove.
ghost predicate V_Word(v_self: int)
{
  (v_self > 0)
}
ghost predicate V_Line(v_self: seq<int>)
{
  (forall i1: int :: 0 <= i1 < |v_self| ==> V_Word(v_self[i1])) && (|v_self| > 0)
}
ghost function f_width(v_line: seq<int>): (v_result: int)
  requires (forall i2: int :: 0 <= i2 < |v_line| ==> V_Word(v_line[i2]))
{ 0 }
// A: the record's table, with the head hint the tool emits today.
ghost function f_all_fit_A(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i7: int :: 0 <= i7 < |v_lines| ==> V_Line(v_lines[i7]))
{
  assert |v_lines| > 0 ==> V_Line(v_lines[0]);
  var g0 := true;
  assert g0;
  (forall k1: int :: 0 <= k1 < |v_lines| ==> (f_width(v_lines[k1]) <= v_w))
}
// B: element form.
ghost function f_all_fit_B(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i7: int :: 0 <= i7 < |v_lines| ==> V_Line(v_lines[i7]))
{
  assert |v_lines| > 0 ==> V_Line(v_lines[0]);
  var g0 := true;
  assert g0;
  (forall v_line: seq<int> :: v_line in v_lines ==> (f_width(v_line) <= v_w))
}
// C: the table plus a checked assertion that the element read is valid.
ghost function f_all_fit_C(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i7: int :: 0 <= i7 < |v_lines| ==> V_Line(v_lines[i7]))
{
  var g0 := true;
  assert g0;
  (forall k1: int :: 0 <= k1 < |v_lines| ==> (f_width((var c1 := v_lines[k1]; assert V_Line(c1); c1)) <= v_w))
}
// D: element form plus the same assertion.
ghost function f_all_fit_D(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i7: int :: 0 <= i7 < |v_lines| ==> V_Line(v_lines[i7]))
{
  var g0 := true;
  assert g0;
  (forall v_line: seq<int> :: v_line in v_lines ==> (assert V_Line(v_line); (f_width(v_line) <= v_w)))
}
