// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Shift = C_Shift(d_worker: int, d_start: int, d_finish: int)
datatype T_Verdict = C_Rested | C_Clash(a_Clash_0: int, a_Clash_1: int)
/*@Proper*/ /*#1*/ ghost predicate V_Proper(v_self: T_Shift)
{
  ((v_self.d_start >= 0) && (v_self.d_finish > v_self.d_start))
}
/*@main*/ /*#2*/  ghost function f_main(v_xs: seq<T_Shift>): (v_result: T_Verdict)
  /*#3*/ requires (forall i1: int :: 0 <= i1 < |v_xs| ==> V_Proper(v_xs[i1]))
  /*#4*/ ensures f_sound(v_xs, v_result)
  /*#5*/ ensures ((v_result == C_Rested) == f_rested(v_xs, 0))
  /*#6*/ ensures f_earliest(v_xs, v_result)
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#9*/
  var g0 := (|v_xs| < 2); /*#7*/
  var g1 := (|v_xs| >= 2); /*#8*/
  assert g0 || g1; /*#10*/
  assert !(g0 && g1); /*#11*/
  if g0 then C_Rested else
  f_find(v_xs, 0, 1)
}
/*@find*/ /*#13*/  ghost function f_find(v_xs: seq<T_Shift>, v_i: int, v_j: int): (v_result: T_Verdict)
  /*#14*/ requires (forall i4: int :: 0 <= i4 < |v_xs| ==> V_Proper(v_xs[i4]))
  /*#15*/ requires (((0 <= v_i) && (v_i < v_j)) && (v_j <= |v_xs|))
  /*#16*/ requires f_calm_rows(v_xs, 0, v_i)
  /*#17*/ requires f_quiet(v_xs, v_i, (v_i + 1), v_j)
  /*#18*/ ensures f_sound(v_xs, v_result)
  /*#19*/ ensures ((v_result == C_Rested) == f_pairs_ok(v_xs, v_i, v_j))
  /*#20*/ ensures f_earliest(v_xs, v_result)
  /*#12*/ decreases |v_xs| - v_i, |v_xs| - v_j
{
  // added: class 1, rule quantified form, used for all arguments
  FreeOfAllAll(); RestedAllAll(); CalmRowsAllAll(); QuietAllAll();
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#25*/
  var g0 := ((v_j < |v_xs|) && f_clash(v_xs[v_i], v_xs[v_j])); /*#21*/
  var g1 := ((v_j < |v_xs|) && (!f_clash(v_xs[v_i], v_xs[v_j]))); /*#22*/
  var g2 := ((v_j == |v_xs|) && ((v_i + 2) <= |v_xs|)); /*#23*/
  var g3 := ((v_j == |v_xs|) && ((v_i + 2) > |v_xs|)); /*#24*/
  assert g0 || g1 || g2 || g3; /*#26*/
  assert !(g0 && g1); /*#27*/
  assert !(g0 && g2); /*#28*/
  assert !(g1 && g2); /*#29*/
  assert !(g0 && g3); /*#30*/
  assert !(g1 && g3); /*#31*/
  assert !(g2 && g3); /*#32*/
  if g0 then C_Clash(v_i, v_j) else
  if g1 then f_find(v_xs, v_i, (v_j + 1)) else
  if g2 then f_find(v_xs, (v_i + 1), (v_i + 2)) else
  C_Rested
}
/*@gap*/ /*#33*/  ghost function f_gap(v_a: T_Shift, v_b: T_Shift): (v_result: int)
{
  var g0 := true; /*#34*/
  assert g0; /*#35*/
  (v_b.d_start - v_a.d_finish)
}
/*@clash*/ /*#36*/  ghost function f_clash(v_a: T_Shift, v_b: T_Shift): (v_result: bool)
{
  var g0 := true; /*#37*/
  assert g0; /*#38*/
  (((v_a.d_worker == v_b.d_worker) && (f_gap(v_a, v_b) < 11)) && (f_gap(v_b, v_a) < 11))
}
/*@sound*/ /*#39*/  ghost function f_sound(v_xs: seq<T_Shift>, v_v: T_Verdict): (v_result: bool)
  /*#40*/ requires (forall i8: int :: 0 <= i8 < |v_xs| ==> V_Proper(v_xs[i8]))
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#44*/
  var s0 := v_v; /*#41*/
  var g0 := s0.C_Rested?; /*#42*/
  var g1 := s0.C_Clash?; /*#43*/
  assert g0 || g1; /*#45*/
  assert !(g0 && g1); /*#46*/
  if g0 then true else
  (var v_i := s0.a_Clash_0; var v_j := s0.a_Clash_1; ((((0 <= v_i) && (v_i < v_j)) && (v_j < |v_xs|)) && f_clash(v_xs[v_i], v_xs[v_j])))
}
/*@earliest*/ /*#47*/  ghost function f_earliest(v_xs: seq<T_Shift>, v_v: T_Verdict): (v_result: bool)
  /*#48*/ requires (forall i9: int :: 0 <= i9 < |v_xs| ==> V_Proper(v_xs[i9]))
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#52*/
  var s0 := v_v; /*#49*/
  var g0 := s0.C_Rested?; /*#50*/
  var g1 := s0.C_Clash?; /*#51*/
  assert g0 || g1; /*#53*/
  assert !(g0 && g1); /*#54*/
  if g0 then true else
  (var v_i := s0.a_Clash_0; var v_j := s0.a_Clash_1; (((((0 <= v_i) && (v_i < v_j)) && (v_j <= |v_xs|)) && f_calm_rows(v_xs, 0, v_i)) && f_quiet(v_xs, v_i, (v_i + 1), v_j)))
}
/*@free_of*/ /*#56*/  ghost function f_free_of(v_s: T_Shift, v_xs: seq<T_Shift>, v_j: int): (v_result: bool)
  /*#57*/ requires (forall i10: int :: 0 <= i10 < |v_xs| ==> V_Proper(v_xs[i10]))
  /*#58*/ requires ((0 <= v_j) && (v_j <= |v_xs|))
  /*#55*/ decreases |v_xs| - v_j
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#61*/
  var g0 := (v_j == |v_xs|); /*#59*/
  var g1 := (v_j < |v_xs|); /*#60*/
  assert g0 || g1; /*#62*/
  assert !(g0 && g1); /*#63*/
  if g0 then true else
  ((!f_clash(v_s, v_xs[v_j])) && f_free_of(v_s, v_xs, (v_j + 1)))
}
/*@rested*/ /*#65*/  ghost function f_rested(v_xs: seq<T_Shift>, v_i: int): (v_result: bool)
  /*#66*/ requires (forall i11: int :: 0 <= i11 < |v_xs| ==> V_Proper(v_xs[i11]))
  /*#67*/ requires ((0 <= v_i) && (v_i <= |v_xs|))
  /*#64*/ decreases |v_xs| - v_i
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#70*/
  var g0 := (v_i == |v_xs|); /*#68*/
  var g1 := (v_i < |v_xs|); /*#69*/
  assert g0 || g1; /*#71*/
  assert !(g0 && g1); /*#72*/
  if g0 then true else
  (f_free_of(v_xs[v_i], v_xs, (v_i + 1)) && f_rested(v_xs, (v_i + 1)))
}
/*@pairs_ok*/ /*#73*/  ghost function f_pairs_ok(v_xs: seq<T_Shift>, v_i: int, v_j: int): (v_result: bool)
  /*#74*/ requires (forall i12: int :: 0 <= i12 < |v_xs| ==> V_Proper(v_xs[i12]))
  /*#75*/ requires (((0 <= v_i) && (v_i < v_j)) && (v_j <= |v_xs|))
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#77*/
  var g0 := true; /*#76*/
  assert g0; /*#78*/
  (f_free_of(v_xs[v_i], v_xs, v_j) && f_rested(v_xs, (v_i + 1)))
}
/*@calm_rows*/ /*#80*/  ghost function f_calm_rows(v_xs: seq<T_Shift>, v_k: int, v_i: int): (v_result: bool)
  /*#81*/ requires (forall i13: int :: 0 <= i13 < |v_xs| ==> V_Proper(v_xs[i13]))
  /*#82*/ requires (((0 <= v_k) && (v_k <= v_i)) && (v_i <= |v_xs|))
  /*#79*/ decreases |v_xs| - v_k
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#85*/
  var g0 := (v_k == v_i); /*#83*/
  var g1 := (v_k < v_i); /*#84*/
  assert g0 || g1; /*#86*/
  assert !(g0 && g1); /*#87*/
  if g0 then true else
  (f_free_of(v_xs[v_k], v_xs, (v_k + 1)) && f_calm_rows(v_xs, (v_k + 1), v_i))
}
/*@quiet*/ /*#89*/  ghost function f_quiet(v_xs: seq<T_Shift>, v_i: int, v_a: int, v_b: int): (v_result: bool)
  /*#90*/ requires (forall i14: int :: 0 <= i14 < |v_xs| ==> V_Proper(v_xs[i14]))
  /*#91*/ requires ((0 <= v_i) && (v_i < |v_xs|))
  /*#92*/ requires (((0 <= v_a) && (v_a <= v_b)) && (v_b <= |v_xs|))
  /*#88*/ decreases |v_xs| - v_a
{
  assert |v_xs| > 0 ==> V_Proper(v_xs[0]); /*#95*/
  var g0 := (v_a == v_b); /*#93*/
  var g1 := (v_a < v_b); /*#94*/
  assert g0 || g1; /*#96*/
  assert !(g0 && g1); /*#97*/
  if g0 then true else
  ((!f_clash(v_xs[v_i], v_xs[v_a])) && f_quiet(v_xs, v_i, (v_a + 1), v_b))
}

// added: class 1, rule quantified form (FreeOfAll), with rule use for all arguments
lemma FreeOfAll(s: T_Shift, xs: seq<T_Shift>, j: int)
  requires (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= j <= |xs|
  ensures f_free_of(s, xs, j) <==> (forall k: int :: j <= k < |xs| ==> !f_clash(s, xs[k]))
  decreases |xs| - j
{
}
lemma FreeOfAllAll()
  ensures forall s: T_Shift, xs: seq<T_Shift>, j: int :: (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= j <= |xs| ==> (f_free_of(s, xs, j) <==> (forall k: int :: j <= k < |xs| ==> !f_clash(s, xs[k])))
{
  forall s: T_Shift, xs: seq<T_Shift>, j: int | (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= j <= |xs| { FreeOfAll(s, xs, j); }
}

// added: class 1, rule quantified form (RestedAll), with rule use for all arguments
lemma RestedAll(xs: seq<T_Shift>, i: int)
  requires (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i <= |xs|
  ensures f_rested(xs, i) <==> (forall k: int :: i <= k < |xs| ==> f_free_of(xs[k], xs, k + 1))
  decreases |xs| - i
{
}
lemma RestedAllAll()
  ensures forall xs: seq<T_Shift>, i: int :: (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i <= |xs| ==> (f_rested(xs, i) <==> (forall k: int :: i <= k < |xs| ==> f_free_of(xs[k], xs, k + 1)))
{
  forall xs: seq<T_Shift>, i: int | (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i <= |xs| { RestedAll(xs, i); }
}

// added: class 1, rule quantified form (CalmRowsAll), with rule use for all arguments
lemma CalmRowsAll(xs: seq<T_Shift>, k: int, i: int)
  requires (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= k <= i <= |xs|
  ensures f_calm_rows(xs, k, i) <==> (forall r: int :: k <= r < i ==> f_free_of(xs[r], xs, r + 1))
  decreases i - k
{
}
lemma CalmRowsAllAll()
  ensures forall xs: seq<T_Shift>, k: int, i: int :: (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= k <= i <= |xs| ==> (f_calm_rows(xs, k, i) <==> (forall r: int :: k <= r < i ==> f_free_of(xs[r], xs, r + 1)))
{
  forall xs: seq<T_Shift>, k: int, i: int | (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= k <= i <= |xs| { CalmRowsAll(xs, k, i); }
}

// added: class 1, rule quantified form (QuietAll), with rule use for all arguments
lemma QuietAll(xs: seq<T_Shift>, i: int, a: int, b: int)
  requires (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i < |xs| && 0 <= a <= b <= |xs|
  ensures f_quiet(xs, i, a, b) <==> (forall c: int :: a <= c < b ==> !f_clash(xs[i], xs[c]))
  decreases b - a
{
}
lemma QuietAllAll()
  ensures forall xs: seq<T_Shift>, i: int, a: int, b: int :: (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i < |xs| && 0 <= a <= b <= |xs| ==> (f_quiet(xs, i, a, b) <==> (forall c: int :: a <= c < b ==> !f_clash(xs[i], xs[c])))
{
  forall xs: seq<T_Shift>, i: int, a: int, b: int | (forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n])) && 0 <= i < |xs| && 0 <= a <= b <= |xs| { QuietAll(xs, i, a, b); }
}
