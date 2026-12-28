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
/*@clashes_exact*/ /*#30*/  ghost function f_clashes_exact(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_clashes: seq<int>, v_i: int): (v_result: bool)
  /*#31*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#32*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#29*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#33*/
  var g1 := (v_i < |v_base|); /*#34*/
  assert g0 || g1; /*#35*/
  assert !(g0 && g1); /*#36*/
  if g0 then true else
  (((v_i in v_clashes) == f_is_conflict(f_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]))) && f_clashes_exact(v_base, v_ours, v_theirs, v_clashes, (v_i + 1)))
}
/*@merged_exact*/ /*#38*/  ghost function f_merged_exact(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_merged: seq<T_Setting>, v_i: int): (v_result: bool)
  /*#39*/ requires (((|v_ours| == |v_base|) && (|v_theirs| == |v_base|)) && (|v_merged| == |v_base|))
  /*#40*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#37*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#41*/
  var g1 := (v_i < |v_base|); /*#42*/
  assert g0 || g1; /*#43*/
  assert !(g0 && g1); /*#44*/
  if g0 then true else
  ((v_merged[v_i] == f_settled(f_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]), v_base[v_i])) && f_merged_exact(v_base, v_ours, v_theirs, v_merged, (v_i + 1)))
}
/*@within*/ /*#46*/  ghost function f_within(v_xs: seq<int>, v_lo: int, v_hi: int): (v_result: bool)
  /*#45*/ decreases |v_xs|
{
  var g0 := (|v_xs| == 0); /*#47*/
  var g1 := (|v_xs| > 0); /*#48*/
  assert g0 || g1; /*#49*/
  assert !(g0 && g1); /*#50*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#51*/
  if g0 then true else
  (((v_lo <= v_xs[0]) && (v_xs[0] < v_hi)) && f_within(v_xs[1..], v_lo, v_hi))
}
/*@sound*/ /*#52*/  ghost function f_sound(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_r: T_Report): (v_result: bool)
  /*#53*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
{
  var s0 := v_r; /*#54*/
  var g0 := s0.C_Merged?; /*#55*/
  var g1 := s0.C_Conflicts?; /*#56*/
  assert g0 || g1; /*#57*/
  assert !(g0 && g1); /*#58*/
  if g0 then (var v_ms := s0.a_Merged_0; (((|v_ms| == |v_base|) && f_merged_exact(v_base, v_ours, v_theirs, v_ms, 0)) && f_clashes_exact(v_base, v_ours, v_theirs, (var nil9: seq<int> := []; nil9), 0))) else
  (var v_cs := s0.a_Conflicts_0; ((((|v_cs| > 0) && ordered(v_cs)) && f_within(v_cs, 0, |v_base|)) && f_clashes_exact(v_base, v_ours, v_theirs, v_cs, 0)))
}
/*@walk*/ /*#60*/  ghost function f_walk(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_i: int): (v_result: T_Acc)
  /*#61*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#62*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#63*/ ensures (|v_result.d_merged| == (|v_base| - v_i))
  /*#64*/ ensures f_within(v_result.d_clashes, v_i, |v_base|)
  /*#65*/ ensures ordered(v_result.d_clashes)
  /*#66*/ ensures f_clashes_exact(v_base, v_ours, v_theirs, v_result.d_clashes, v_i)
  /*#59*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#67*/
  var g1 := (v_i < |v_base|); /*#68*/
  assert g0 || g1; /*#69*/
  assert !(g0 && g1); /*#70*/
  if g0 then C_Acc((var nil10: seq<T_Setting> := []; nil10), (var nil11: seq<int> := []; nil11)) else
  f_step(f_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]), v_base[v_i], v_i, f_walk(v_base, v_ours, v_theirs, (v_i + 1)))
}
/*@step*/ /*#71*/  ghost function f_step(v_m: T_Merge, v_base: T_Setting, v_i: int, v_rest: T_Acc): (v_result: T_Acc)
  /*#72*/ ensures (|v_result.d_merged| == (|v_rest.d_merged| + 1))
  /*#73*/ ensures (v_result.d_merged[0] == f_settled(v_m, v_base))
  /*#74*/ ensures (v_result.d_merged[1..] == v_rest.d_merged)
  /*#75*/ ensures (f_is_conflict(v_m) ==> (v_result.d_clashes == ([v_i] + v_rest.d_clashes)))
  /*#76*/ ensures ((!f_is_conflict(v_m)) ==> (v_result.d_clashes == v_rest.d_clashes))
{
  var s0 := v_m; /*#77*/
  var g0 := s0.C_Take?; /*#78*/
  var g1 := s0.C_Conflict?; /*#79*/
  assert g0 || g1; /*#80*/
  assert !(g0 && g1); /*#81*/
  if g0 then (var v_s := s0.a_Take_0; v_rest.(d_merged := ([v_s] + v_rest.d_merged))) else
  C_Acc(([v_base] + v_rest.d_merged), ([v_i] + v_rest.d_clashes))
}
/*@report*/ /*#82*/  ghost function f_report(v_a: T_Acc): (v_result: T_Report)
{
  var g0 := (|v_a.d_clashes| == 0); /*#83*/
  var g1 := (|v_a.d_clashes| > 0); /*#84*/
  assert g0 || g1; /*#85*/
  assert !(g0 && g1); /*#86*/
  if g0 then C_Merged(v_a.d_merged) else
  C_Conflicts(v_a.d_clashes)
}
/*@main*/ /*#87*/  ghost function f_main(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>): (v_result: T_Report)
  /*#88*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#89*/ ensures f_sound(v_base, v_ours, v_theirs, v_result)
{
  var g0 := true; /*#90*/
  assert g0; /*#91*/
  f_report(f_walk(v_base, v_ours, v_theirs, 0))
}

// ---- reviewer: sketch functions and equality lemmas
/*@merge3*/ /*#1*/  ghost function n_merge3(v_base: T_Setting, v_ours: T_Setting, v_theirs: T_Setting): (v_result: T_Merge)
  /*#2*/ ensures ((v_ours == v_theirs) ==> (v_result == C_Take(v_ours)))
  /*#3*/ ensures ((v_ours == v_base) ==> (v_result == C_Take(v_theirs)))
  /*#4*/ ensures ((v_theirs == v_base) ==> (v_result == C_Take(v_ours)))
  /*#5*/ ensures ((((v_ours != v_theirs) && (v_ours != v_base)) && (v_theirs != v_base)) ==> (v_result == C_Conflict(v_ours, v_theirs)))
{
  var g0 := (v_ours == v_theirs); /*#6*/
  var g1 := (v_ours != v_theirs); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  if g0 then C_Take(v_ours) else
  (
    var g1_0 := (v_ours == v_base); /*#new*/
    var g1_1 := (v_ours != v_base); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then C_Take(v_theirs) else
    (
      var g1_1_0 := (v_theirs == v_base); /*#new*/
      var g1_1_1 := (v_theirs != v_base); /*#new*/
      assert g1_1_0 || g1_1_1; /*#new*/
      assert !(g1_1_0 && g1_1_1); /*#new*/
      if g1_1_0 then C_Take(v_ours) else
      C_Conflict(v_ours, v_theirs)
    )
  )
}

lemma Same_merge3(v_base: T_Setting, v_ours: T_Setting, v_theirs: T_Setting)
  ensures n_merge3(v_base, v_ours, v_theirs) == f_merge3(v_base, v_ours, v_theirs)
{}

/*@clashes_exact*/ /*#30*/  ghost function n_clashes_exact(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_clashes: seq<int>, v_i: int): (v_result: bool)
  /*#31*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#32*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#29*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#33*/
  var g1 := (v_i < |v_base|); /*#34*/
  assert g0 || g1; /*#35*/
  assert !(g0 && g1); /*#36*/
  if g0 then true else
  (((v_i in v_clashes) == n_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]).C_Conflict?) && n_clashes_exact(v_base, v_ours, v_theirs, v_clashes, (v_i + 1)))
}

lemma Same_clashes_exact(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_clashes: seq<int>, v_i: int)
  requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  requires ((0 <= v_i) && (v_i <= |v_base|))
  ensures n_clashes_exact(v_base, v_ours, v_theirs, v_clashes, v_i) == f_clashes_exact(v_base, v_ours, v_theirs, v_clashes, v_i)
  decreases |v_base| - v_i
{}

/*@walk*/ /*#60*/  ghost function n_walk(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_i: int): (v_result: T_Acc)
  /*#61*/ requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  /*#62*/ requires ((0 <= v_i) && (v_i <= |v_base|))
  /*#63*/ ensures (|v_result.d_merged| == (|v_base| - v_i))
  /*#64*/ ensures f_within(v_result.d_clashes, v_i, |v_base|)
  /*#65*/ ensures ordered(v_result.d_clashes)
  /*#66*/ ensures n_clashes_exact(v_base, v_ours, v_theirs, v_result.d_clashes, v_i)
  /*#59*/ decreases |v_base| - v_i
{
  var g0 := (v_i == |v_base|); /*#67*/
  var g1 := (v_i < |v_base|); /*#68*/
  assert g0 || g1; /*#69*/
  assert !(g0 && g1); /*#70*/
  if g0 then C_Acc((var nil10: seq<T_Setting> := []; nil10), (var nil11: seq<int> := []; nil11)) else
  (
    var s1_0 := n_merge3(v_base[v_i], v_ours[v_i], v_theirs[v_i]); /*#new*/
    var s1_1 := n_walk(v_base, v_ours, v_theirs, (v_i + 1)); /*#new*/
    var g1_0 := s1_0.C_Take?; /*#new*/
    var g1_1 := s1_0.C_Conflict?; /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then (var v_s := s1_0.a_Take_0; var v_rest := s1_1; v_rest.(d_merged := ([v_s] + v_rest.d_merged))) else
    (var v_rest := s1_1; C_Acc(([v_base[v_i]] + v_rest.d_merged), ([v_i] + v_rest.d_clashes)))
  )
}

lemma Same_walk(v_base: seq<T_Setting>, v_ours: seq<T_Setting>, v_theirs: seq<T_Setting>, v_i: int)
  requires ((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))
  requires ((0 <= v_i) && (v_i <= |v_base|))
  ensures n_walk(v_base, v_ours, v_theirs, v_i) == f_walk(v_base, v_ours, v_theirs, v_i)
  decreases |v_base| - v_i
{}
