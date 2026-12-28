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
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#47*/
  var g0 := (|v_have| == 0); /*#28*/
  var g1 := (|v_have| > 0); /*#30*/
  assert g0 || g1; /*#48*/
  assert !(g0 && g1); /*#49*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#50*/
  // added: class 2, use of allowed_newer and newer_rises, for all arguments
  AllowedNewerAll(); NewerRisesAll();
  if g0 then (var c4 := C_NoMatch; assert V_Choice(c4); /*#29*/ c4) else
  (
    var g1_0 := (!f_allows(v_req, v_have[0])); /*#31*/
    var g1_1 := f_allows(v_req, v_have[0]); /*#32*/
    assert g1_0 || g1_1; /*#45*/
    assert !(g1_0 && g1_1); /*#46*/
    if g1_0 then f_best(v_req, v_have[1..]) else
    (
      var s1_1_0 := f_best(v_req, v_have[1..]); /*#33*/
      var g1_1_0 := s1_1_0.C_NoMatch?; /*#34*/
      var g1_1_1 := s1_1_0.C_Chosen?; /*#36*/
      assert g1_1_0 || g1_1_1; /*#43*/
      assert !(g1_1_0 && g1_1_1); /*#44*/
      if g1_1_0 then (var c5 := C_Chosen(v_have[0]); assert V_Choice(c5); /*#35*/ c5) else
      (var v_w := s1_1_0.a_Chosen_0;
        var g1_1_1_0 := f_below(v_w, v_have[0]); /*#37*/
        var g1_1_1_1 := (!f_below(v_w, v_have[0])); /*#39*/
        assert g1_1_1_0 || g1_1_1_1; /*#41*/
        assert !(g1_1_1_0 && g1_1_1_1); /*#42*/
        if g1_1_1_0 then (var c6 := C_Chosen(v_have[0]); assert V_Choice(c6); /*#38*/ c6) else
        (var c7 := C_Chosen(v_w); assert V_Choice(c7); /*#40*/ c7)
      )
    )
  )
}
/*@below*/ /*#51*/  ghost function f_below(v_a: T_Version, v_b: T_Version): (v_result: bool)
  /*#52*/ requires V_Version(v_a)
  /*#53*/ requires V_Version(v_b)
{
  var g0 := true; /*#54*/
  assert g0; /*#55*/
  (((v_a.d_major < v_b.d_major) || ((v_a.d_major == v_b.d_major) && (v_a.d_minor < v_b.d_minor))) || (((v_a.d_major == v_b.d_major) && (v_a.d_minor == v_b.d_minor)) && (v_a.d_patch < v_b.d_patch)))
}
/*@upper*/ /*#56*/  ghost function f_upper(v_req: T_Version): (v_result: T_Version)
  /*#57*/ requires V_Version(v_req)
  /*#58*/ ensures V_Version(v_result)
{
  var g0 := (v_req.d_major > 0); /*#59*/
  var g1 := (v_req.d_major == 0); /*#61*/
  assert g0 || g1; /*#68*/
  assert !(g0 && g1); /*#69*/
  if g0 then (var c8 := C_Version((v_req.d_major + 1), 0, 0); assert V_Version(c8); /*#60*/ c8) else
  (
    var g1_0 := (v_req.d_minor > 0); /*#62*/
    var g1_1 := (v_req.d_minor == 0); /*#64*/
    assert g1_0 || g1_1; /*#66*/
    assert !(g1_0 && g1_1); /*#67*/
    if g1_0 then (var c9 := C_Version(0, (v_req.d_minor + 1), 0); assert V_Version(c9); /*#63*/ c9) else
    (var c10 := C_Version(0, 0, (v_req.d_patch + 1)); assert V_Version(c10); /*#65*/ c10)
  )
}
/*@allows*/ /*#70*/  ghost function f_allows(v_req: T_Version, v_v: T_Version): (v_result: bool)
  /*#71*/ requires V_Version(v_req)
  /*#72*/ requires V_Version(v_v)
{
  var g0 := true; /*#73*/
  assert g0; /*#74*/
  ((!f_below(v_v, v_req)) && f_below(v_v, f_upper(v_req)))
}
/*@none_allowed*/ /*#76*/  ghost function f_none_allowed(v_req: T_Version, v_have: seq<T_Version>): (v_result: bool)
  /*#77*/ requires V_Version(v_req)
  /*#78*/ requires (forall i11: int :: 0 <= i11 < |v_have| ==> V_Version(v_have[i11]))
  /*#75*/ decreases |v_have|
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#81*/
  var g0 := (|v_have| == 0); /*#79*/
  var g1 := (|v_have| > 0); /*#80*/
  assert g0 || g1; /*#82*/
  assert !(g0 && g1); /*#83*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#84*/
  if g0 then true else
  ((!f_allows(v_req, v_have[0])) && f_none_allowed(v_req, v_have[1..]))
}
/*@none_newer*/ /*#86*/  ghost function f_none_newer(v_req: T_Version, v_have: seq<T_Version>, v_v: T_Version): (v_result: bool)
  /*#87*/ requires V_Version(v_req)
  /*#88*/ requires (forall i12: int :: 0 <= i12 < |v_have| ==> V_Version(v_have[i12]))
  /*#89*/ requires V_Version(v_v)
  /*#85*/ decreases |v_have|
{
  assert |v_have| > 0 ==> V_Version(v_have[0]); /*#92*/
  var g0 := (|v_have| == 0); /*#90*/
  var g1 := (|v_have| > 0); /*#91*/
  assert g0 || g1; /*#93*/
  assert !(g0 && g1); /*#94*/
  assert |v_have| > 0 ==> v_have == [v_have[0]] + v_have[1..]; /*#95*/
  if g0 then true else
  ((!(f_allows(v_req, v_have[0]) && f_below(v_v, v_have[0]))) && f_none_newer(v_req, v_have[1..], v_v))
}

// added: class 2, fact allowed_newer: none_allowed(req, have) implies none_newer(req, have, v). The body is empty.
lemma AllowedNewer(req: T_Version, have: seq<T_Version>, v: T_Version)
  requires V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v)
  ensures f_none_allowed(req, have) ==> f_none_newer(req, have, v)
  decreases |have|
{
}
// added: class 2, fact newer_rises: (none_newer(req, have, w) and below(w, v)) implies none_newer(req, have, v). The body is empty.
lemma NewerRises(req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version)
  requires V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(w) && V_Version(v)
  ensures f_none_newer(req, have, w) && f_below(w, v) ==> f_none_newer(req, have, v)
  decreases |have|
{
}
// added: class 1, rule use for all arguments, for both facts
lemma AllowedNewerAll()
  ensures forall req: T_Version, have: seq<T_Version>, v: T_Version :: V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v) ==>
    (f_none_allowed(req, have) ==> f_none_newer(req, have, v))
{
  forall req: T_Version, have: seq<T_Version>, v: T_Version | V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(v) { AllowedNewer(req, have, v); }
}
lemma NewerRisesAll()
  ensures forall req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version :: V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(w) && V_Version(v) ==>
    (f_none_newer(req, have, w) && f_below(w, v) ==> f_none_newer(req, have, v))
{
  forall req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version | V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i])) && V_Version(w) && V_Version(v) { NewerRises(req, have, w, v); }
}
