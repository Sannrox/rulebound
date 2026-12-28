// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Label = C_Valid | C_BadCheck(a_BadCheck_0: int) | C_TooShort
/*@Digit*/ /*#1*/ ghost predicate V_Digit(v_self: int)
{
  ((v_self >= 0) && (v_self <= 9))
}
/*@Label*/ /*#2*/ ghost predicate V_Label(v: T_Label)
{
  (v.C_BadCheck? ==> V_Digit(v.a_BadCheck_0))
}
/*@main*/ /*#3*/  ghost function f_main(v_code: seq<int>): (v_result: T_Label)
  /*#4*/ requires (forall i1: int :: 0 <= i1 < |v_code| ==> V_Digit(v_code[i1]))
  /*#5*/ ensures V_Label(v_result)
  /*#6*/ ensures ((v_result == (var c2 := C_TooShort; assert V_Label(c2); /*#7*/ c2)) == (|v_code| < 2))
  /*#8*/ ensures ((|v_code| >= 2) ==> ((v_result == (var c3 := C_Valid; assert V_Label(c3); /*#9*/ c3)) == (f_last(v_code) == f_check(f_init(v_code)))))
  /*#10*/ ensures f_expected(v_code, v_result)
{
  assert |v_code| > 0 ==> V_Digit(v_code[0]); /*#17*/
  var g0 := (|v_code| < 2); /*#11*/
  var g1 := ((|v_code| >= 2) && ((f_full(v_code) % 10) == 0)); /*#13*/
  var g2 := ((|v_code| >= 2) && ((f_full(v_code) % 10) != 0)); /*#15*/
  assert g0 || g1 || g2; /*#18*/
  assert !(g0 && g1); /*#19*/
  assert !(g0 && g2); /*#20*/
  assert !(g1 && g2); /*#21*/
  // added: class 2, use of full_splits at the call of full
  assert |v_code| > 0 ==> (FullSplits(v_code); f_full(v_code) == f_weighted(f_init(v_code)) + f_last(v_code));
  if g0 then (var c4 := C_TooShort; assert V_Label(c4); /*#12*/ c4) else
  if g1 then (var c5 := C_Valid; assert V_Label(c5); /*#14*/ c5) else
  (var c6 := C_BadCheck(f_check(f_init(v_code))); assert V_Label(c6); /*#16*/ c6)
}
/*@expected*/ /*#22*/  ghost function f_expected(v_code: seq<int>, v_r: T_Label): (v_result: bool)
  /*#23*/ requires (forall i7: int :: 0 <= i7 < |v_code| ==> V_Digit(v_code[i7]))
  /*#24*/ requires V_Label(v_r)
{
  assert |v_code| > 0 ==> V_Digit(v_code[0]); /*#29*/
  var s0 := v_r; /*#25*/
  var g0 := s0.C_BadCheck?; /*#26*/
  var g1 := s0.C_Valid?; /*#27*/
  var g2 := s0.C_TooShort?; /*#28*/
  assert g0 || g1 || g2; /*#30*/
  assert !(g0 && g1); /*#31*/
  assert !(g0 && g2); /*#32*/
  assert !(g1 && g2); /*#33*/
  if g0 then (var v_d := s0.a_BadCheck_0; (((|v_code| >= 2) && (v_d == f_check(f_init(v_code)))) && (v_d != f_last(v_code)))) else
  if g1 then true else
  true
}
/*@check*/ /*#34*/  ghost function f_check(v_ds: seq<int>): (v_result: int)
  /*#35*/ requires (forall i8: int :: 0 <= i8 < |v_ds| ==> V_Digit(v_ds[i8]))
  /*#36*/ ensures V_Digit(v_result)
{
  assert |v_ds| > 0 ==> V_Digit(v_ds[0]); /*#39*/
  var g0 := ((f_weighted(v_ds) % 10) == 0); /*#37*/
  var g1 := ((f_weighted(v_ds) % 10) > 0); /*#38*/
  assert g0 || g1; /*#40*/
  assert !(g0 && g1); /*#41*/
  if g0 then 0 else
  (10 - (f_weighted(v_ds) % 10))
}
/*@weighted*/ /*#43*/  ghost function f_weighted(v_ds: seq<int>): (v_result: int)
  /*#44*/ requires (forall i9: int :: 0 <= i9 < |v_ds| ==> V_Digit(v_ds[i9]))
  /*#45*/ ensures (v_result >= 0)
  /*#42*/ decreases |v_ds|
{
  assert |v_ds| > 0 ==> V_Digit(v_ds[0]); /*#49*/
  var g0 := (|v_ds| == 0); /*#46*/
  var g1 := ((|v_ds| > 0) && ((|v_ds| % 2) == 1)); /*#47*/
  var g2 := ((|v_ds| > 0) && ((|v_ds| % 2) != 1)); /*#48*/
  assert g0 || g1 || g2; /*#50*/
  assert !(g0 && g1); /*#51*/
  assert !(g0 && g2); /*#52*/
  assert !(g1 && g2); /*#53*/
  assert |v_ds| > 0 ==> v_ds == [v_ds[0]] + v_ds[1..]; /*#54*/
  if g0 then 0 else
  if g1 then ((3 * v_ds[0]) + f_weighted(v_ds[1..])) else
  (v_ds[0] + f_weighted(v_ds[1..]))
}
/*@full*/ /*#56*/  ghost function f_full(v_ds: seq<int>): (v_result: int)
  /*#57*/ requires (forall i10: int :: 0 <= i10 < |v_ds| ==> V_Digit(v_ds[i10]))
  /*#58*/ ensures (v_result >= 0)
  /*#55*/ decreases |v_ds|
{
  assert |v_ds| > 0 ==> V_Digit(v_ds[0]); /*#62*/
  var g0 := (|v_ds| == 0); /*#59*/
  var g1 := ((|v_ds| > 0) && ((|v_ds| % 2) == 1)); /*#60*/
  var g2 := ((|v_ds| > 0) && ((|v_ds| % 2) != 1)); /*#61*/
  assert g0 || g1 || g2; /*#63*/
  assert !(g0 && g1); /*#64*/
  assert !(g0 && g2); /*#65*/
  assert !(g1 && g2); /*#66*/
  assert |v_ds| > 0 ==> v_ds == [v_ds[0]] + v_ds[1..]; /*#67*/
  if g0 then 0 else
  if g1 then (v_ds[0] + f_full(v_ds[1..])) else
  ((3 * v_ds[0]) + f_full(v_ds[1..]))
}
/*@init*/ /*#69*/  ghost function f_init(v_xs: seq<int>): (v_result: seq<int>)
  /*#70*/ requires (forall i11: int :: 0 <= i11 < |v_xs| ==> V_Digit(v_xs[i11]))
  /*#71*/ requires (|v_xs| > 0)
  /*#72*/ ensures (forall i12: int :: 0 <= i12 < |v_result| ==> V_Digit(v_result[i12]))
  /*#73*/ ensures ((|v_result| + 1) == |v_xs|)
  /*#68*/ decreases |v_xs|
{
  assert |v_xs| > 0 ==> V_Digit(v_xs[0]); /*#76*/
  var g0 := (|v_xs| == 1); /*#74*/
  var g1 := (|v_xs| > 1); /*#75*/
  assert g0 || g1; /*#77*/
  assert !(g0 && g1); /*#78*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#79*/
  if g0 then (var nil13: seq<int> := []; nil13) else
  ([v_xs[0]] + f_init(v_xs[1..]))
}
/*@last*/ /*#80*/  ghost function f_last(v_xs: seq<int>): (v_result: int)
  /*#81*/ requires (forall i14: int :: 0 <= i14 < |v_xs| ==> V_Digit(v_xs[i14]))
  /*#82*/ requires (|v_xs| > 0)
  /*#83*/ ensures V_Digit(v_result)
{
  assert |v_xs| > 0 ==> V_Digit(v_xs[0]); /*#85*/
  var g0 := true; /*#84*/
  assert g0; /*#86*/
  v_xs[(|v_xs| - 1)]
}

// added: class 2, fact full_splits: len(ds) > 0 implies full(ds) == weighted(init(ds)) + last(ds).
// The backend's own induction guess is switched off: with it the lemma times out.
lemma {:induction false} FullSplits(ds: seq<int>)
  requires forall i: int :: 0 <= i < |ds| ==> V_Digit(ds[i])
  requires |ds| > 0
  ensures f_full(ds) == f_weighted(f_init(ds)) + f_last(ds)
  decreases |ds|
{
  // added: class 1, rule induction step: the lemma calls itself on the tail, as full does
  if |ds| > 1 { FullSplits(ds[1..]); }
}
