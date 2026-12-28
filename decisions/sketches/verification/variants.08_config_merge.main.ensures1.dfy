// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Setting = C_Unset | C_Value(a_Value_0: int)
datatype T_Merge = C_Take(a_Take_0: T_Setting) | C_Conflict(a_Conflict_0: T_Setting, a_Conflict_1: T_Setting)
datatype T_Report = C_Merged(a_Merged_0: seq<T_Setting>) | C_Conflicts(a_Conflicts_0: seq<int>)
datatype T_Acc = C_Acc(d_merged: seq<T_Setting>, d_clashes: seq<int>)
/*@merge3*/ /*#1*/  ghost function f_merge3(v_base: T_Setting, v_ours: T_Setting, v_theirs: T_Setting): (v_result: T_Merge)
  /*#2*/ ensures ((v_ours == v_theirs) ==> (v_result == C_Take(v_ours)))
  /*#3*/ ensures ((v_ours == v_base) ==> (v_result == C_Take(v_theirs)))
  /*#4*/ ensures ((v_theirs == v_base) ==> (v_result == C_Take(v_ours)))
  /*#5*/ ensures ((((v_ours != v_theirs) && (v_ours != v_base)) && (v_theirs != v_base)) ==> (v_result == C_Conflict(v_ours, v_theirs)))
{
  var g0 := (v_ours == v_theirs); /*#6*/
  var g1 := ((v_ours != v_theirs) && (v_ours == v_base)); /*#7*/
  var g2 := (((v_ours != v_theirs) && (v_ours != v_base)) && (v_theirs == v_base)); /*#8*/
  var g3 := (((v_ours != v_theirs) && (v_ours != v_base)) && (v_theirs != v_base)); /*#9*/
  assert g0 || g1 || g2 || g3; /*#10*/
  assert !(g0 && g1); /*#11*/
  assert !(g0 && g2); /*#12*/
  assert !(g1 && g2); /*#13*/
  assert !(g0 && g3); /*#14*/
  assert !(g1 && g3); /*#15*/
  assert !(g2 && g3); /*#16*/
  if g0 then C_Take(v_ours) else
  if g1 then C_Take(v_theirs) else
  if g2 then C_Take(v_ours) else
  C_Conflict(v_ours, v_theirs)
}
/*@is_conflict*/ /*#17*/  ghost function f_is_conflict(v_m: T_Merge): (v_result: bool)
{
  var s0 := v_m; /*#18*/
  var g0 := s0.C_Take?; /*#19*/
  var g1 := s0.C_Conflict?; /*#20*/
  assert g0 || g1; /*#21*/
  assert !(g0 && g1); /*#22*/
  if g0 then false else
  true
}
/*@settled*/ /*#23*/  ghost function f_settled(v_m: T_Merge, v_base: T_Setting): (v_result: T_Setting)
{
  var s0 := v_m; /*#24*/
  var g0 := s0.C_Take?; /*#25*/
  var g1 := s0.C_Conflict?; /*#26*/
  assert g0 || g1; /*#27*/
  assert !(g0 && g1); /*#28*/
  if g0 then (var v_s := s0.a_Take_0; v_s) else
  v_base
}
/*@clashes_exact*/ /*#29*/  ghost function f_clashes_exact(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_clashes: seq<int>, v_i: int): (v_result: bool)
  /*#30*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#31*/ requires ((0 <= v_i) && (v_i <= |v_base|))
{
  var g0 := true; /*#32*/
  assert g0; /*#33*/
  (forall v_k: int :: v_i <= v_k < |v_base| ==> ((v_k in v_clashes) == f_is_conflict(f_merge3(v_base[v_k], v_ours[v_k], v_theirs[v_k]))))
}
/*@sound*/ /*#34*/  ghost function f_sound(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_r: T_Report): (v_result: bool)
  /*#35*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
{
  var s0 := v_r; /*#36*/
  var g0 := s0.C_Merged?; /*#37*/
  var g1 := s0.C_Conflicts?; /*#38*/
  assert g0 || g1; /*#39*/
  assert !(g0 && g1); /*#40*/
  if g0 then (var v_ms := s0.a_Merged_0; (((|v_ms| == |v_base|) && (forall v_k: int :: 0 <= v_k < |v_base| ==> (v_ms[v_k] == f_settled(f_merge3(v_base[v_k], v_ours[v_k], v_theirs[v_k]), v_base[v_k])))) && f_clashes_exact(v_base, v_ours, v_theirs, (var nil9: seq<int> := []; nil9), 0))) else
  (var v_cs := s0.a_Conflicts_0; ((((|v_cs| > 0) && ordered(v_cs)) && (forall k10: int :: 0 <= k10 < |v_cs| ==> (0 <= v_cs[k10] < |v_base|))) && f_clashes_exact(v_base, v_ours, v_theirs, v_cs, 0)))
}
/*@walk*/ /*#42*/  ghost function f_walk(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_i: int): (v_result: T_Acc)
  /*#43*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#44*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#45*/ ensures (|v_result.d_merged| == (|v_base| - v_i))
  /*#46*/ ensures (var list11 := v_result.d_clashes; forall k12: int :: 0 <= k12 < |list11| ==> (v_i <= list11[k12] < |v_base|))
  /*#47*/ ensures ordered(v_result.d_clashes)
  /*#48*/ ensures f_clashes_exact(v_base, v_ours, v_theirs, v_result.d_clashes, v_i)
  /*#41*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#49*/
  var g1 := (v_i < |v_base|); /*#50*/
  assert g0 || g1; /*#51*/
  assert !(g0 && g1); /*#52*/
  if g0 then C_Acc((var nil13: seq<T_Setting> := []; nil13), (var nil14: seq<int> := []; nil14)) else
  f_step(f_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]), v_base[v_i], v_i, f_walk(v_base, v_ours, v_theirs, (v_i + 1)))
}
/*@step*/ /*#53*/  ghost function f_step(v_m: T_Merge, v_base: T_Setting, v_i: int, v_rest: T_Acc): (v_result: T_Acc)
  /*#54*/ ensures (|v_result.d_merged| == (|v_rest.d_merged| + 1))
  /*#55*/ ensures (v_result.d_merged[0] == f_settled(v_m, v_base))
  /*#56*/ ensures (v_result.d_merged[1..] == v_rest.d_merged)
  /*#57*/ ensures (f_is_conflict(v_m) ==> (v_result.d_clashes == ([v_i] + v_rest.d_clashes)))
  /*#58*/ ensures ((!f_is_conflict(v_m)) ==> (v_result.d_clashes == v_rest.d_clashes))
{
  var s0 := v_m; /*#59*/
  var g0 := s0.C_Take?; /*#60*/
  var g1 := s0.C_Conflict?; /*#61*/
  assert g0 || g1; /*#62*/
  assert !(g0 && g1); /*#63*/
  if g0 then (var v_s := s0.a_Take_0; v_rest.(d_merged := ([v_s] + v_rest.d_merged))) else
  C_Acc(([v_base] + v_rest.d_merged), ([v_i] + v_rest.d_clashes))
}
/*@report*/ /*#64*/  ghost function f_report(v_a: T_Acc): (v_result: T_Report)
{
  var g0 := (|v_a.d_clashes| == 0); /*#65*/
  var g1 := (|v_a.d_clashes| > 0); /*#66*/
  assert g0 || g1; /*#67*/
  assert !(g0 && g1); /*#68*/
  if g0 then C_Merged(v_a.d_merged) else
  C_Conflicts(v_a.d_clashes)
}
/*@main*/ /*#69*/  ghost function f_main(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>): (v_result: T_Report)
  /*#70*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#71*/ ensures f_sound(v_base, v_ours, v_theirs, v_result)
{
  var g0 := true; /*#72*/
  assert g0; /*#73*/
  // added: class 2, use of walk_settles at the call of walk
  WalkSettles(v_base, v_ours, v_theirs, 0);
  f_report(f_walk(v_base, v_ours, v_theirs, 0))
}

// added: class 2, fact walk_settles: all(k in i..len(base), walk(base, ours, theirs, i).merged[k - i] == settled(merge3(base[k], ours[k], theirs[k]), base[k])).
// The lemma carries the measure of walk and its body is empty.
lemma WalkSettles(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, i: int)
  requires |ours| == |base| && |theirs| == |base|
  requires 0 <= i <= |base|
  ensures forall k: int :: i <= k < |base| ==>
    f_walk(base, ours, theirs, i).d_merged[k - i] == f_settled(f_merge3(base[k], ours[k], theirs[k]), base[k])
  decreases |base| - i
{
}
