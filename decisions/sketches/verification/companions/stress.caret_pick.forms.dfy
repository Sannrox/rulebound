// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Version = C_Version(d_major: int, d_minor: int, d_patch: int)
datatype T_Choice = C_Chosen(a_Chosen_0: T_Version) | C_NoMatch
/*@Part*/ /*#1*/ ghost predicate V_Part(v_self: int)
{
  (v_self >= 0)
}
/*@Version*/ /*#2*/ ghost predicate V_Version(v: T_Version)
{
  V_Part(v.d_major) && V_Part(v.d_minor) && V_Part(v.d_patch)
}
/*@Choice*/ /*#3*/ ghost predicate V_Choice(v: T_Choice)
{
  (v.C_Chosen? ==> V_Version(v.a_Chosen_0))
}
/*@main*/ /*#4*/  ghost function f_main(v_req: T_Version, v_have: seq<T_Version>): (v_result: T_Choice)
  /*#5*/ requires V_Version(v_req)
  /*#6*/ requires (forall i1: int :: 0 <= i1 < |v_have| ==> V_Version(v_have[i1]))
  /*#7*/ ensures V_Choice(v_result)
  /*#8*/ ensures f_picks(v_req, v_have, v_result)
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#10*/
  var g0 := true; /*#9*/
  assert g0; /*#11*/
  f_best(v_req, v_have)
}
/*@picks*/ /*#12*/  ghost function f_picks(v_req: T_Version, v_have: seq<T_Version>, v_c: T_Choice): (v_result: bool)
  /*#13*/ requires V_Version(v_req)
  /*#14*/ requires (forall i2: int :: 0 <= i2 < |v_have| ==> V_Version(v_have[i2]))
  /*#15*/ requires V_Choice(v_c)
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#19*/
  var s0 := v_c; /*#16*/
  var g0 := s0.C_NoMatch?; /*#17*/
  var g1 := s0.C_Chosen?; /*#18*/
  assert g0 || g1; /*#20*/
  assert !(g0 && g1); /*#21*/
  if g0 then f_none_allowed(v_req, v_have) else
  (var v_v := s0.a_Chosen_0; (((v_v in v_have) && f_allows(v_req, v_v)) && f_none_newer(v_req, v_have, v_v)))
}
/*@best*/ /*#23*/  ghost function f_best(v_req: T_Version, v_have: seq<T_Version>): (v_result: T_Choice)
  /*#24*/ requires V_Version(v_req)
  /*#25*/ requires (forall i3: int :: 0 <= i3 < |v_have| ==> V_Version(v_have[i3]))
  /*#26*/ ensures V_Choice(v_result)
  /*#27*/ ensures f_picks(v_req, v_have, v_result)
  /*#22*/ decreases |v_have|
{
  // added: class 1, rule quantified form, used for all arguments
  NoneAllowedAllAll(); NoneNewerAllAll();
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#32*/
  var g0 := (|v_have| == 0); /*#28*/
  var g1 := ((|v_have| > 0) && (!f_allows(v_req, v_have[0]))); /*#30*/
  var g2 := ((|v_have| > 0) && f_allows(v_req, v_have[0])); /*#31*/
  assert g0 || g1 || g2; /*#33*/
  assert !(g0 && g1); /*#34*/
  assert !(g0 && g2); /*#35*/
  assert !(g1 && g2); /*#36*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#37*/
  if g0 then (var c4 := C_NoMatch; assert V_Choice(c4); /*#29*/ c4) else
  if g1 then f_best(v_req, v_have[1..]) else
  f_newer(v_have[0], f_best(v_req, v_have[1..]))
}
/*@newer*/ /*#38*/  ghost function f_newer(v_v: T_Version, v_c: T_Choice): (v_result: T_Choice)
  /*#39*/ requires V_Version(v_v)
  /*#40*/ requires V_Choice(v_c)
  /*#41*/ ensures V_Choice(v_result)
{
  var s0 := v_c; /*#42*/
  var g0 := s0.C_NoMatch?; /*#43*/
  var g1 := s0.C_Chosen?; /*#45*/
  assert g0 || g1; /*#46*/
  assert !(g0 && g1); /*#47*/
  if g0 then (var c5 := C_Chosen(v_v); assert V_Choice(c5); /*#44*/ c5) else
  (var v_w := s0.a_Chosen_0; f_later(v_v, v_w))
}
/*@later*/ /*#48*/  ghost function f_later(v_v: T_Version, v_w: T_Version): (v_result: T_Choice)
  /*#49*/ requires V_Version(v_v)
  /*#50*/ requires V_Version(v_w)
  /*#51*/ ensures V_Choice(v_result)
{
  var g0 := f_below(v_w, v_v); /*#52*/
  var g1 := (!f_below(v_w, v_v)); /*#54*/
  assert g0 || g1; /*#56*/
  assert !(g0 && g1); /*#57*/
  if g0 then (var c6 := C_Chosen(v_v); assert V_Choice(c6); /*#53*/ c6) else
  (var c7 := C_Chosen(v_w); assert V_Choice(c7); /*#55*/ c7)
}
/*@below*/ /*#58*/  ghost function f_below(v_a: T_Version, v_b: T_Version): (v_result: bool)
  /*#59*/ requires V_Version(v_a)
  /*#60*/ requires V_Version(v_b)
{
  var g0 := true; /*#61*/
  assert g0; /*#62*/
  (((v_a.d_major < v_b.d_major) || ((v_a.d_major == v_b.d_major) && (v_a.d_minor < v_b.d_minor))) || (((v_a.d_major == v_b.d_major) && (v_a.d_minor == v_b.d_minor)) && (v_a.d_patch < v_b.d_patch)))
}
/*@upper*/ /*#63*/  ghost function f_upper(v_req: T_Version): (v_result: T_Version)
  /*#64*/ requires V_Version(v_req)
  /*#65*/ ensures V_Version(v_result)
{
  var g0 := (v_req.d_major > 0); /*#66*/
  var g1 := ((v_req.d_major == 0) && (v_req.d_minor > 0)); /*#68*/
  var g2 := ((v_req.d_major == 0) && (v_req.d_minor == 0)); /*#70*/
  assert g0 || g1 || g2; /*#72*/
  assert !(g0 && g1); /*#73*/
  assert !(g0 && g2); /*#74*/
  assert !(g1 && g2); /*#75*/
  if g0 then (var c8 := C_Version((v_req.d_major + 1), 0, 0); assert V_Version(c8); /*#67*/ c8) else
  if g1 then (var c9 := C_Version(0, (v_req.d_minor + 1), 0); assert V_Version(c9); /*#69*/ c9) else
  (var c10 := C_Version(0, 0, (v_req.d_patch + 1)); assert V_Version(c10); /*#71*/ c10)
}
/*@allows*/ /*#76*/  ghost function f_allows(v_req: T_Version, v_v: T_Version): (v_result: bool)
  /*#77*/ requires V_Version(v_req)
  /*#78*/ requires V_Version(v_v)
{
  var g0 := true; /*#79*/
  assert g0; /*#80*/
  ((!f_below(v_v, v_req)) && f_below(v_v, f_upper(v_req)))
}
/*@none_allowed*/ /*#82*/  ghost function f_none_allowed(v_req: T_Version, v_have: seq<T_Version>): (v_result: bool)
  /*#83*/ requires V_Version(v_req)
  /*#84*/ requires (forall i11: int :: 0 <= i11 < |v_have| ==> V_Version(v_have[i11]))
  /*#81*/ decreases |v_have|
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#87*/
  var g0 := (|v_have| == 0); /*#85*/
  var g1 := (|v_have| > 0); /*#86*/
  assert g0 || g1; /*#88*/
  assert !(g0 && g1); /*#89*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#90*/
  if g0 then true else
  ((!f_allows(v_req, v_have[0])) && f_none_allowed(v_req, v_have[1..]))
}
/*@none_newer*/ /*#92*/  ghost function f_none_newer(v_req: T_Version, v_have: seq<T_Version>, v_v: T_Version): (v_result: bool)
  /*#93*/ requires V_Version(v_req)
  /*#94*/ requires (forall i12: int :: 0 <= i12 < |v_have| ==> V_Version(v_have[i12]))
  /*#95*/ requires V_Version(v_v)
  /*#91*/ decreases |v_have|
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#98*/
  var g0 := (|v_have| == 0); /*#96*/
  var g1 := (|v_have| > 0); /*#97*/
  assert g0 || g1; /*#99*/
  assert !(g0 && g1); /*#100*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#101*/
  if g0 then true else
  ((!(f_allows(v_req, v_have[0]) && f_below(v_v, v_have[0]))) && f_none_newer(v_req, v_have[1..], v_v))
}

// added: class 1, rule quantified form (NoneAllowedAll), with rule use for all arguments
lemma NoneAllowedAll(req: T_Version, have: seq<T_Version>)
  requires V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i]))
  ensures f_none_allowed(req, have) <==> (forall k: int :: 0 <= k < |have| ==> !f_allows(req, have[k]))
  decreases |have|
{
}
lemma NoneAllowedAllAll()
  ensures forall req: T_Version, have: seq<T_Version> :: V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) ==> (f_none_allowed(req, have) <==> (forall k: int :: 0 <= k < |have| ==> !f_allows(req, have[k])))
{
  forall req: T_Version, have: seq<T_Version> | V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) { NoneAllowedAll(req, have); }
}
// added: class 1, rule quantified form (NoneNewerAll), with rule use for all arguments
lemma NoneNewerAll(req: T_Version, have: seq<T_Version>, v: T_Version)
  requires V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v)
  ensures f_none_newer(req, have, v) <==> (forall k: int :: 0 <= k < |have| ==> !(f_allows(req, have[k]) && f_below(v, have[k])))
  decreases |have|
{
}
lemma NoneNewerAllAll()
  ensures forall req: T_Version, have: seq<T_Version>, v: T_Version :: V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v) ==> (f_none_newer(req, have, v) <==> (forall k: int :: 0 <= k < |have| ==> !(f_allows(req, have[k]) && f_below(v, have[k]))))
{
  forall req: T_Version, have: seq<T_Version>, v: T_Version | V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v) { NoneNewerAll(req, have, v); }
}
