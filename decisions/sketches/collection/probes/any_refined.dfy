// Reviewer probe: any(line in lines, width(line) > w) over a list of refined elements,
// in the element form the record's table prescribes for `any`.
ghost predicate V_Word(v_self: int) { (v_self > 0) }
ghost predicate V_Line(v_self: seq<int>)
{
  (forall i1: int :: 0 <= i1 < |v_self| ==> V_Word(v_self[i1])) && (|v_self| > 0)
}
ghost function f_width(v_line: seq<int>): (v_result: int)
  requires (forall i2: int :: 0 <= i2 < |v_line| ==> V_Word(v_line[i2]))
  decreases |v_line|
{
  if |v_line| == 0 then 0 else if |v_line| == 1 then v_line[0] else ((v_line[0] + 1) + f_width(v_line[1..]))
}
// element form, as the table says
ghost function f_any_wide(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i8: int :: 0 <= i8 < |v_lines| ==> V_Line(v_lines[i8]))
{
  (exists v_line: seq<int> :: v_line in v_lines && (f_width(v_line) > v_w))
}
// element form reading the head, any(line in lines, line[0] > w): needs |line| > 0 from the refinement
ghost function f_any_head(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i8: int :: 0 <= i8 < |v_lines| ==> V_Line(v_lines[i8]))
{
  (exists v_line: seq<int> :: v_line in v_lines && (v_line[0] > v_w))
}
// index form for comparison
ghost function f_any_head_idx(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  requires (forall i8: int :: 0 <= i8 < |v_lines| ==> V_Line(v_lines[i8]))
{
  (exists k: int :: 0 <= k < |v_lines| && (v_lines[k][0] > v_w))
}
