// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Dir = C_Up | C_Down
datatype T_Car = C_Car(d_at: int, d_dir: T_Dir)
datatype T_Next = C_Stop(a_Stop_0: int, a_Stop_1: T_Dir) | C_Idle
/*@Floor*/ /*#1*/ ghost predicate V_Floor(v_self: int)
{
  ((v_self >= 0) && (v_self <= 40))
}
/*@Car*/ /*#2*/ ghost predicate V_Car(v: T_Car)
{
  V_Floor(v.d_at)
}
/*@Next*/ /*#3*/ ghost predicate V_Next(v: T_Next)
{
  (v.C_Stop? ==> V_Floor(v.a_Stop_0))
}
/*@main*/ /*#4*/  ghost function f_main(v_car: T_Car, v_calls: seq<int>): (v_result: T_Next)
  /*#5*/ requires V_Car(v_car)
  /*#6*/ requires (forall i1: int :: 0 <= i1 < |v_calls| ==> V_Floor(v_calls[i1]))
  /*#7*/ ensures V_Next(v_result)
  /*#8*/ ensures ((v_result == (var c2 := C_Idle; assert V_Next(c2); /*#9*/ c2)) == (|v_calls| == 0))
  /*#10*/ ensures f_keeps(v_car, v_calls, v_result)
{
  assert |v_calls| > 0 ==> V_Floor(v_calls[0]); /*#17*/
  var g0 := (|v_calls| == 0); /*#11*/
  var g1 := ((|v_calls| > 0) && f_any_ahead(v_calls, v_car.d_dir, v_car.d_at)); /*#13*/
  var g2 := ((|v_calls| > 0) && (!f_any_ahead(v_calls, v_car.d_dir, v_car.d_at))); /*#15*/
  assert g0 || g1 || g2; /*#18*/
  assert !(g0 && g1); /*#19*/
  assert !(g0 && g2); /*#20*/
  assert !(g1 && g2); /*#21*/
  if g0 then (var c3 := C_Idle; assert V_Next(c3); /*#12*/ c3) else
  if g1 then (var c4 := C_Stop(f_nearest(v_calls, v_car.d_dir, v_car.d_at), v_car.d_dir); assert V_Next(c4); /*#14*/ c4) else
  (var c5 := C_Stop(f_nearest(v_calls, f_flip(v_car.d_dir), v_car.d_at), f_flip(v_car.d_dir)); assert V_Next(c5); /*#16*/ c5)
}
/*@keeps*/ /*#22*/  ghost function f_keeps(v_car: T_Car, v_calls: seq<int>, v_n: T_Next): (v_result: bool)
  /*#23*/ requires V_Car(v_car)
  /*#24*/ requires (forall i6: int :: 0 <= i6 < |v_calls| ==> V_Floor(v_calls[i6]))
  /*#25*/ requires V_Next(v_n)
{
  assert |v_calls| > 0 ==> V_Floor(v_calls[0]); /*#29*/
  var s0 := v_n; /*#26*/
  var g0 := s0.C_Idle?; /*#27*/
  var g1 := s0.C_Stop?; /*#28*/
  assert g0 || g1; /*#30*/
  assert !(g0 && g1); /*#31*/
  if g0 then (|v_calls| == 0) else
  (var v_f := s0.a_Stop_0; var v_d := s0.a_Stop_1; ((((v_f in v_calls) && f_ahead(v_d, v_car.d_at, v_f)) && f_no_closer(v_calls, v_d, v_car.d_at, v_f)) && ((v_d == v_car.d_dir) == f_any_ahead(v_calls, v_car.d_dir, v_car.d_at))))
}
/*@flip*/ /*#32*/  ghost function f_flip(v_d: T_Dir): (v_result: T_Dir)
{
  var s0 := v_d; /*#33*/
  var g0 := s0.C_Up?; /*#34*/
  var g1 := s0.C_Down?; /*#35*/
  assert g0 || g1; /*#36*/
  assert !(g0 && g1); /*#37*/
  if g0 then C_Down else
  C_Up
}
/*@ahead*/ /*#38*/  ghost function f_ahead(v_d: T_Dir, v_at: int, v_f: int): (v_result: bool)
{
  var s0 := v_d; /*#39*/
  var g0 := s0.C_Up?; /*#40*/
  var g1 := s0.C_Down?; /*#41*/
  assert g0 || g1; /*#42*/
  assert !(g0 && g1); /*#43*/
  if g0 then (v_f >= v_at) else
  (v_f <= v_at)
}
/*@strictly*/ /*#44*/  ghost function f_strictly(v_d: T_Dir, v_x: int, v_f: int): (v_result: bool)
{
  var s0 := v_d; /*#45*/
  var g0 := s0.C_Up?; /*#46*/
  var g1 := s0.C_Down?; /*#47*/
  assert g0 || g1; /*#48*/
  assert !(g0 && g1); /*#49*/
  if g0 then (v_x < v_f) else
  (v_x > v_f)
}
/*@any_ahead*/ /*#51*/  ghost function f_any_ahead(v_calls: seq<int>, v_d: T_Dir, v_at: int): (v_result: bool)
  /*#52*/ requires (forall i9: int :: 0 <= i9 < |v_calls| ==> V_Floor(v_calls[i9]))
  /*#50*/ decreases |v_calls|
{
  assert |v_calls| > 0 ==> V_Floor(v_calls[0]); /*#55*/
  var g0 := (|v_calls| == 0); /*#53*/
  var g1 := (|v_calls| > 0); /*#54*/
  assert g0 || g1; /*#56*/
  assert !(g0 && g1); /*#57*/
  assert |v_calls| > 0 ==> v_calls == [v_calls[0]] + v_calls[1..]; /*#58*/
  if g0 then false else
  (f_ahead(v_d, v_at, v_calls[0]) || f_any_ahead(v_calls[1..], v_d, v_at))
}
/*@no_closer*/ /*#60*/  ghost function f_no_closer(v_calls: seq<int>, v_d: T_Dir, v_at: int, v_f: int): (v_result: bool)
  /*#61*/ requires (forall i10: int :: 0 <= i10 < |v_calls| ==> V_Floor(v_calls[i10]))
  /*#59*/ decreases |v_calls|
{
  assert |v_calls| > 0 ==> V_Floor(v_calls[0]); /*#64*/
  var g0 := (|v_calls| == 0); /*#62*/
  var g1 := (|v_calls| > 0); /*#63*/
  assert g0 || g1; /*#65*/
  assert !(g0 && g1); /*#66*/
  assert |v_calls| > 0 ==> v_calls == [v_calls[0]] + v_calls[1..]; /*#67*/
  if g0 then true else
  ((!(f_ahead(v_d, v_at, v_calls[0]) && f_strictly(v_d, v_calls[0], v_f))) && f_no_closer(v_calls[1..], v_d, v_at, v_f))
}
/*@nearest*/ /*#69*/  ghost function f_nearest(v_calls: seq<int>, v_d: T_Dir, v_at: int): (v_result: int)
  /*#70*/ requires (forall i11: int :: 0 <= i11 < |v_calls| ==> V_Floor(v_calls[i11]))
  /*#71*/ requires f_any_ahead(v_calls, v_d, v_at)
  /*#72*/ ensures V_Floor(v_result)
  /*#73*/ ensures (v_result in v_calls)
  /*#74*/ ensures f_ahead(v_d, v_at, v_result)
  /*#75*/ ensures f_no_closer(v_calls, v_d, v_at, v_result)
  /*#68*/ decreases |v_calls|
{
  // added: class 1, rule quantified form, used for all arguments
  AnyAheadSomeAll(); NoCloserAllAll();
  assert |v_calls| > 0 ==> V_Floor(v_calls[0]); /*#80*/
  var g0 := (|v_calls| == 1); /*#76*/
  var g1 := ((|v_calls| > 1) && (!f_any_ahead(v_calls[1..], v_d, v_at))); /*#77*/
  var g2 := (((|v_calls| > 1) && f_any_ahead(v_calls[1..], v_d, v_at)) && (!f_ahead(v_d, v_at, v_calls[0]))); /*#78*/
  var g3 := (((|v_calls| > 1) && f_any_ahead(v_calls[1..], v_d, v_at)) && f_ahead(v_d, v_at, v_calls[0])); /*#79*/
  assert g0 || g1 || g2 || g3; /*#81*/
  assert !(g0 && g1); /*#82*/
  assert !(g0 && g2); /*#83*/
  assert !(g1 && g2); /*#84*/
  assert !(g0 && g3); /*#85*/
  assert !(g1 && g3); /*#86*/
  assert !(g2 && g3); /*#87*/
  assert |v_calls| > 0 ==> v_calls == [v_calls[0]] + v_calls[1..]; /*#88*/
  if g0 then v_calls[0] else
  if g1 then v_calls[0] else
  if g2 then f_nearest(v_calls[1..], v_d, v_at) else
  f_closer(v_d, v_calls[0], f_nearest(v_calls[1..], v_d, v_at))
}
/*@closer*/ /*#89*/  ghost function f_closer(v_d: T_Dir, v_a: int, v_b: int): (v_result: int)
  /*#90*/ requires V_Floor(v_a)
  /*#91*/ requires V_Floor(v_b)
  /*#92*/ ensures V_Floor(v_result)
{
  var s0 := v_d; /*#93*/
  var g0 := s0.C_Up?; /*#94*/
  var g1 := s0.C_Down?; /*#95*/
  assert g0 || g1; /*#96*/
  assert !(g0 && g1); /*#97*/
  if g0 then f_least(v_a, v_b) else
  f_most(v_a, v_b)
}
/*@least*/ /*#98*/  ghost function f_least(v_a: int, v_b: int): (v_result: int)
  /*#99*/ requires V_Floor(v_a)
  /*#100*/ requires V_Floor(v_b)
  /*#101*/ ensures V_Floor(v_result)
{
  var g0 := (v_a <= v_b); /*#102*/
  var g1 := (v_a > v_b); /*#103*/
  assert g0 || g1; /*#104*/
  assert !(g0 && g1); /*#105*/
  if g0 then v_a else
  v_b
}
/*@most*/ /*#106*/  ghost function f_most(v_a: int, v_b: int): (v_result: int)
  /*#107*/ requires V_Floor(v_a)
  /*#108*/ requires V_Floor(v_b)
  /*#109*/ ensures V_Floor(v_result)
{
  var g0 := (v_a >= v_b); /*#110*/
  var g1 := (v_a < v_b); /*#111*/
  assert g0 || g1; /*#112*/
  assert !(g0 && g1); /*#113*/
  if g0 then v_a else
  v_b
}

// added: class 1, rule quantified form (AnyAheadSome), with rule use for all arguments
lemma AnyAheadSome(calls: seq<int>, d: T_Dir, at: int)
  requires (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i]))
  ensures f_any_ahead(calls, d, at) <==> ((exists k: int :: 0 <= k < |calls| && f_ahead(d, at, calls[k])) || (exists c: int :: c in calls && f_ahead(d, at, c)))
  decreases |calls|
{
}
lemma AnyAheadSomeAll()
  ensures forall calls: seq<int>, d: T_Dir, at: int :: (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i])) ==> (f_any_ahead(calls, d, at) <==> ((exists k: int :: 0 <= k < |calls| && f_ahead(d, at, calls[k])) || (exists c: int :: c in calls && f_ahead(d, at, c))))
{
  forall calls: seq<int>, d: T_Dir, at: int | (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i])) { AnyAheadSome(calls, d, at); }
}

// added: class 1, rule quantified form (NoCloserAll), with rule use for all arguments
lemma NoCloserAll(calls: seq<int>, d: T_Dir, at: int, f: int)
  requires (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i]))
  ensures f_no_closer(calls, d, at, f) <==> (forall k: int :: 0 <= k < |calls| ==> !(f_ahead(d, at, calls[k]) && f_strictly(d, calls[k], f)))
  decreases |calls|
{
}
lemma NoCloserAllAll()
  ensures forall calls: seq<int>, d: T_Dir, at: int, f: int :: (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i])) ==> (f_no_closer(calls, d, at, f) <==> (forall k: int :: 0 <= k < |calls| ==> !(f_ahead(d, at, calls[k]) && f_strictly(d, calls[k], f))))
{
  forall calls: seq<int>, d: T_Dir, at: int, f: int | (forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i])) { NoCloserAll(calls, d, at, f); }
}
