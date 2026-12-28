// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Tok = C_Open(a_Open_0: int) | C_Close(a_Close_0: int) | C_Text
datatype T_Verdict = C_Balanced | C_Mismatch(a_Mismatch_0: int) | C_Unclosed(a_Unclosed_0: int)
/*@main*/ /*#1*/  ghost function f_main(v_ts: seq<T_Tok>): (v_result: T_Verdict)
  /*#2*/ ensures f_located(v_ts, v_result)
  /*#3*/ ensures f_fits(v_ts, 0, v_result)
  /*#4*/ ensures ((v_result == C_Balanced) == f_nested(v_ts))
{
  var g0 := true; /*#5*/
  assert g0; /*#6*/
  f_scan(v_ts, 0, (var nil2: seq<int> := []; nil2))
}
/*@scan*/ /*#8*/  ghost function f_scan(v_ts: seq<T_Tok>, v_i: int, v_stack: seq<int>): (v_result: T_Verdict)
  /*#9*/ requires ((0 <= v_i) && (v_i <= |v_ts|))
  /*#10*/ ensures f_located(v_ts, v_result)
  /*#11*/ ensures f_fits(v_ts[v_i..], |v_stack|, v_result)
  /*#7*/ decreases |v_ts| - v_i
{
  var g0 := ((v_i == |v_ts|) && (|v_stack| == 0)); /*#12*/
  var g1 := ((v_i == |v_ts|) && (|v_stack| > 0)); /*#13*/
  var g2 := ((v_i < |v_ts|) && (v_ts[v_i] == C_Text)); /*#14*/
  var g3 := ((v_i < |v_ts|) && f_opens(v_ts[v_i])); /*#15*/
  var g4 := ((((v_i < |v_ts|) && f_closes(v_ts[v_i])) && (|v_stack| > 0)) && (v_stack[0] == f_kind(v_ts[v_i]))); /*#16*/
  var g5 := (((v_i < |v_ts|) && f_closes(v_ts[v_i])) && ((|v_stack| == 0) || (v_stack[0] != f_kind(v_ts[v_i])))); /*#17*/
  assert g0 || g1 || g2 || g3 || g4 || g5; /*#18*/
  assert !(g0 && g1); /*#19*/
  assert !(g0 && g2); /*#20*/
  assert !(g1 && g2); /*#21*/
  assert !(g0 && g3); /*#22*/
  assert !(g1 && g3); /*#23*/
  assert !(g2 && g3); /*#24*/
  assert !(g0 && g4); /*#25*/
  assert !(g1 && g4); /*#26*/
  assert !(g2 && g4); /*#27*/
  assert !(g3 && g4); /*#28*/
  assert !(g0 && g5); /*#29*/
  assert !(g1 && g5); /*#30*/
  assert !(g2 && g5); /*#31*/
  assert !(g3 && g5); /*#32*/
  assert !(g4 && g5); /*#33*/
  assert |v_stack| > 0 ==> v_stack == [v_stack[0]] + v_stack[1..]; /*#34*/
  if g0 then C_Balanced else
  if g1 then C_Unclosed(|v_stack|) else
  if g2 then f_scan(v_ts, (v_i + 1), v_stack) else
  if g3 then f_scan(v_ts, (v_i + 1), ([f_kind(v_ts[v_i])] + v_stack)) else
  if g4 then f_scan(v_ts, (v_i + 1), v_stack[1..]) else
  C_Mismatch(v_i)
}
/*@opens*/ /*#35*/  ghost function f_opens(v_t: T_Tok): (v_result: bool)
{
  var s0 := v_t; /*#36*/
  var g0 := s0.C_Open?; /*#37*/
  var g1 := s0.C_Close?; /*#38*/
  var g2 := s0.C_Text?; /*#39*/
  assert g0 || g1 || g2; /*#40*/
  assert !(g0 && g1); /*#41*/
  assert !(g0 && g2); /*#42*/
  assert !(g1 && g2); /*#43*/
  if g0 then true else
  if g1 then false else
  false
}
/*@closes*/ /*#44*/  ghost function f_closes(v_t: T_Tok): (v_result: bool)
{
  var s0 := v_t; /*#45*/
  var g0 := s0.C_Open?; /*#46*/
  var g1 := s0.C_Close?; /*#47*/
  var g2 := s0.C_Text?; /*#48*/
  assert g0 || g1 || g2; /*#49*/
  assert !(g0 && g1); /*#50*/
  assert !(g0 && g2); /*#51*/
  assert !(g1 && g2); /*#52*/
  if g0 then false else
  if g1 then true else
  false
}
/*@kind*/ /*#53*/  ghost function f_kind(v_t: T_Tok): (v_result: int)
{
  var s0 := v_t; /*#54*/
  var g0 := s0.C_Open?; /*#55*/
  var g1 := s0.C_Close?; /*#56*/
  var g2 := s0.C_Text?; /*#57*/
  assert g0 || g1 || g2; /*#58*/
  assert !(g0 && g1); /*#59*/
  assert !(g0 && g2); /*#60*/
  assert !(g1 && g2); /*#61*/
  if g0 then (var v_k := s0.a_Open_0; v_k) else
  if g1 then (var v_k := s0.a_Close_0; v_k) else
  (-1)
}
/*@located*/ /*#62*/  ghost function f_located(v_ts: seq<T_Tok>, v_v: T_Verdict): (v_result: bool)
{
  var s0 := v_v; /*#63*/
  var g0 := s0.C_Balanced?; /*#64*/
  var g1 := s0.C_Mismatch?; /*#65*/
  var g2 := s0.C_Unclosed?; /*#66*/
  assert g0 || g1 || g2; /*#67*/
  assert !(g0 && g1); /*#68*/
  assert !(g0 && g2); /*#69*/
  assert !(g1 && g2); /*#70*/
  if g0 then true else
  if g1 then (var v_p := s0.a_Mismatch_0; (((0 <= v_p) && (v_p < |v_ts|)) && f_closes(v_ts[v_p]))) else
  (var v_n := s0.a_Unclosed_0; (v_n > 0))
}
/*@fits*/ /*#71*/  ghost function f_fits(v_ts: seq<T_Tok>, v_d: int, v_v: T_Verdict): (v_result: bool)
{
  var s0 := v_v; /*#72*/
  var g0 := s0.C_Balanced?; /*#73*/
  var g1 := s0.C_Unclosed?; /*#74*/
  var g2 := s0.C_Mismatch?; /*#75*/
  assert g0 || g1 || g2; /*#76*/
  assert !(g0 && g1); /*#77*/
  assert !(g0 && g2); /*#78*/
  assert !(g1 && g2); /*#79*/
  if g0 then (((v_d + f_net(v_ts)) == 0) && f_never_negative(v_ts, v_d)) else
  if g1 then (var v_n := s0.a_Unclosed_0; ((((v_d + f_net(v_ts)) == v_n) && (v_n > 0)) && f_never_negative(v_ts, v_d))) else
  true
}
/*@delta*/ /*#80*/  ghost function f_delta(v_t: T_Tok): (v_result: int)
{
  var s0 := v_t; /*#81*/
  var g0 := s0.C_Open?; /*#82*/
  var g1 := s0.C_Close?; /*#83*/
  var g2 := s0.C_Text?; /*#84*/
  assert g0 || g1 || g2; /*#85*/
  assert !(g0 && g1); /*#86*/
  assert !(g0 && g2); /*#87*/
  assert !(g1 && g2); /*#88*/
  if g0 then 1 else
  if g1 then (-1) else
  0
}
/*@net*/ /*#90*/  ghost function f_net(v_ts: seq<T_Tok>): (v_result: int)
  /*#89*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#91*/
  var g1 := (|v_ts| > 0); /*#92*/
  assert g0 || g1; /*#93*/
  assert !(g0 && g1); /*#94*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#95*/
  if g0 then 0 else
  (f_delta(v_ts[0]) + f_net(v_ts[1..]))
}
/*@never_negative*/ /*#97*/  ghost function f_never_negative(v_ts: seq<T_Tok>, v_d: int): (v_result: bool)
  /*#96*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#98*/
  var g1 := (|v_ts| > 0); /*#99*/
  assert g0 || g1; /*#100*/
  assert !(g0 && g1); /*#101*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#102*/
  if g0 then true else
  (((v_d + f_delta(v_ts[0])) >= 0) && f_never_negative(v_ts[1..], (v_d + f_delta(v_ts[0]))))
}
/*@nested*/ /*#103*/  ghost function f_nested(v_ts: seq<T_Tok>): (v_result: bool)
{
  var g0 := true; /*#104*/
  assert g0; /*#105*/
  f_reduces(f_strip(v_ts), |v_ts|)
}
/*@strip*/ /*#107*/  ghost function f_strip(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#108*/ ensures (|v_result| <= |v_ts|)
  /*#106*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#109*/
  var g1 := ((|v_ts| > 0) && (v_ts[0] == C_Text)); /*#110*/
  var g2 := ((|v_ts| > 0) && (v_ts[0] != C_Text)); /*#111*/
  assert g0 || g1 || g2; /*#112*/
  assert !(g0 && g1); /*#113*/
  assert !(g0 && g2); /*#114*/
  assert !(g1 && g2); /*#115*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#116*/
  if g0 then (var nil7: seq<T_Tok> := []; nil7) else
  if g1 then f_strip(v_ts[1..]) else
  ([v_ts[0]] + f_strip(v_ts[1..]))
}
/*@pair*/ /*#117*/  ghost function f_pair(v_a: T_Tok, v_b: T_Tok): (v_result: bool)
{
  var s0 := v_a; /*#118*/
  var s1 := v_b; /*#119*/
  var g0 := s0.C_Open? && s1.C_Close?; /*#120*/
  var g1 := s0.C_Open? && s1.C_Open?; /*#121*/
  var g2 := s0.C_Open? && s1.C_Text?; /*#122*/
  var g3 := s0.C_Close?; /*#123*/
  var g4 := s0.C_Text?; /*#124*/
  assert g0 || g1 || g2 || g3 || g4; /*#125*/
  assert !(g0 && g1); /*#126*/
  assert !(g0 && g2); /*#127*/
  assert !(g1 && g2); /*#128*/
  assert !(g0 && g3); /*#129*/
  assert !(g1 && g3); /*#130*/
  assert !(g2 && g3); /*#131*/
  assert !(g0 && g4); /*#132*/
  assert !(g1 && g4); /*#133*/
  assert !(g2 && g4); /*#134*/
  assert !(g3 && g4); /*#135*/
  if g0 then (var v_x := s0.a_Open_0; var v_y := s1.a_Close_0; (v_x == v_y)) else
  if g1 then false else
  if g2 then false else
  if g3 then false else
  false
}
/*@cancel*/ /*#137*/  ghost function f_cancel(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#138*/ ensures (|v_result| <= |v_ts|)
  /*#136*/ decreases |v_ts|
{
  var g0 := (|v_ts| < 2); /*#139*/
  var g1 := ((|v_ts| >= 2) && f_pair(v_ts[0], v_ts[1])); /*#140*/
  var g2 := ((|v_ts| >= 2) && (!f_pair(v_ts[0], v_ts[1]))); /*#141*/
  assert g0 || g1 || g2; /*#142*/
  assert !(g0 && g1); /*#143*/
  assert !(g0 && g2); /*#144*/
  assert !(g1 && g2); /*#145*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#146*/
  if g0 then v_ts else
  if g1 then v_ts[2..] else
  ([v_ts[0]] + f_cancel(v_ts[1..]))
}
/*@reduces*/ /*#148*/  ghost function f_reduces(v_ts: seq<T_Tok>, v_fuel: int): (v_result: bool)
  /*#149*/ requires (v_fuel >= 0)
  /*#147*/ decreases v_fuel
{
  var g0 := (v_fuel == 0); /*#150*/
  var g1 := ((v_fuel > 0) && (f_cancel(v_ts) == v_ts)); /*#151*/
  var g2 := ((v_fuel > 0) && (f_cancel(v_ts) != v_ts)); /*#152*/
  assert g0 || g1 || g2; /*#153*/
  assert !(g0 && g1); /*#154*/
  assert !(g0 && g2); /*#155*/
  assert !(g1 && g2); /*#156*/
  if g0 then (|v_ts| == 0) else
  if g1 then (|v_ts| == 0) else
  f_reduces(f_cancel(v_ts), (v_fuel - 1))
}

// ---- reviewer: sketch functions and equality lemmas
/*@scan*/ /*#8*/  ghost function n_scan(v_ts: seq<T_Tok>, v_i: int, v_stack: seq<int>): (v_result: T_Verdict)
  /*#9*/ requires ((0 <= v_i) && (v_i <= |v_ts|))
  /*#10*/ ensures n_located(v_ts, v_result)
  /*#11*/ ensures f_fits(v_ts[v_i..], |v_stack|, v_result)
  /*#7*/ decreases |v_ts| - v_i
{
  var g0 := (v_i == |v_ts|); /*#new*/
  var g1 := (v_i < |v_ts|); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_stack| > 0 ==> v_stack == [v_stack[0]] + v_stack[1..]; /*#34*/
  if g0 then (
    var g0_0 := (|v_stack| == 0); /*#new*/
    var g0_1 := (|v_stack| > 0); /*#new*/
    assert g0_0 || g0_1; /*#new*/
    assert !(g0_0 && g0_1); /*#new*/
    if g0_0 then C_Balanced else
    C_Unclosed(|v_stack|)
  ) else
  (
    var s1_0 := v_ts[v_i]; /*#new*/
    var g1_0 := s1_0.C_Text?; /*#new*/
    var g1_1 := s1_0.C_Open?; /*#new*/
    var g1_2 := s1_0.C_Close?; /*#new*/
    assert g1_0 || g1_1 || g1_2; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    assert !(g1_0 && g1_2); /*#new*/
    assert !(g1_1 && g1_2); /*#new*/
    if g1_0 then n_scan(v_ts, (v_i + 1), v_stack) else
    if g1_1 then (var v_k := s1_0.a_Open_0; n_scan(v_ts, (v_i + 1), ([v_k] + v_stack))) else
    (var v_k := s1_0.a_Close_0;
      var g1_2_0 := ((|v_stack| > 0) && (v_stack[0] == v_k)); /*#new*/
      var g1_2_1 := ((|v_stack| == 0) || (v_stack[0] != v_k)); /*#new*/
      assert g1_2_0 || g1_2_1; /*#new*/
      assert !(g1_2_0 && g1_2_1); /*#new*/
      if g1_2_0 then n_scan(v_ts, (v_i + 1), v_stack[1..]) else
      C_Mismatch(v_i))
  )
}

lemma Same_scan(v_ts: seq<T_Tok>, v_i: int, v_stack: seq<int>)
  requires ((0 <= v_i) && (v_i <= |v_ts|))
  ensures n_scan(v_ts, v_i, v_stack) == f_scan(v_ts, v_i, v_stack)
  decreases |v_ts| - v_i
{}

/*@located*/ /*#62*/  ghost function n_located(v_ts: seq<T_Tok>, v_v: T_Verdict): (v_result: bool)
{
  var s0 := v_v; /*#63*/
  var g0 := s0.C_Balanced?; /*#64*/
  var g1 := s0.C_Mismatch?; /*#65*/
  var g2 := s0.C_Unclosed?; /*#66*/
  assert g0 || g1 || g2; /*#67*/
  assert !(g0 && g1); /*#68*/
  assert !(g0 && g2); /*#69*/
  assert !(g1 && g2); /*#70*/
  if g0 then true else
  if g1 then (var v_p := s0.a_Mismatch_0; (((0 <= v_p) && (v_p < |v_ts|)) && v_ts[v_p].C_Close?)) else
  (var v_n := s0.a_Unclosed_0; (v_n > 0))
}

lemma Same_located(v_ts: seq<T_Tok>, v_v: T_Verdict)
  ensures n_located(v_ts, v_v) == f_located(v_ts, v_v)
{}

/*@strip*/ /*#107*/  ghost function n_strip(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#108*/ ensures (|v_result| <= |v_ts|)
  /*#106*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#109*/
  var g1 := (|v_ts| > 0); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#116*/
  if g0 then (var nil7: seq<T_Tok> := []; nil7) else
  (
    var g1_0 := (v_ts[0] == C_Text); /*#new*/
    var g1_1 := (v_ts[0] != C_Text); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then n_strip(v_ts[1..]) else
    ([v_ts[0]] + n_strip(v_ts[1..]))
  )
}

lemma Same_strip(v_ts: seq<T_Tok>)
  ensures n_strip(v_ts) == f_strip(v_ts)
  decreases |v_ts|
{}

/*@pair*/ /*#117*/  ghost function n_pair(v_a: T_Tok, v_b: T_Tok): (v_result: bool)
{
  var g0 := true; /*#new*/
  assert g0; /*#new*/
  ((v_a.C_Open? && v_b.C_Close?) && (f_kind(v_a) == f_kind(v_b)))
}

lemma Same_pair(v_a: T_Tok, v_b: T_Tok)
  ensures n_pair(v_a, v_b) == f_pair(v_a, v_b)
{}

/*@cancel*/ /*#137*/  ghost function n_cancel(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#138*/ ensures (|v_result| <= |v_ts|)
  /*#136*/ decreases |v_ts|
{
  var g0 := (|v_ts| < 2); /*#139*/
  var g1 := (|v_ts| >= 2); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#146*/
  if g0 then v_ts else
  (
    var g1_0 := n_pair(v_ts[0], v_ts[1]); /*#new*/
    var g1_1 := (!n_pair(v_ts[0], v_ts[1])); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then v_ts[2..] else
    ([v_ts[0]] + n_cancel(v_ts[1..]))
  )
}

lemma Same_cancel(v_ts: seq<T_Tok>)
  ensures n_cancel(v_ts) == f_cancel(v_ts)
  decreases |v_ts|
{ if |v_ts| >= 2 { Same_pair(v_ts[0], v_ts[1]); Same_cancel(v_ts[1..]); } }

/*@reduces*/ /*#148*/  ghost function n_reduces(v_ts: seq<T_Tok>, v_fuel: int): (v_result: bool)
  /*#149*/ requires (v_fuel >= 0)
  /*#147*/ decreases v_fuel
{
  var g0 := (v_fuel == 0); /*#150*/
  var g1 := (v_fuel > 0); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  if g0 then (|v_ts| == 0) else
  (
    var g1_0 := (n_cancel(v_ts) == v_ts); /*#new*/
    var g1_1 := (n_cancel(v_ts) != v_ts); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then (|v_ts| == 0) else
    n_reduces(n_cancel(v_ts), (v_fuel - 1))
  )
}

lemma Same_reduces(v_ts: seq<T_Tok>, v_fuel: int)
  requires (v_fuel >= 0)
  ensures n_reduces(v_ts, v_fuel) == f_reduces(v_ts, v_fuel)
  decreases v_fuel
{ Same_cancel(v_ts); forall t: seq<T_Tok> { Same_cancel(t); } if v_fuel > 0 && f_cancel(v_ts) != v_ts { Same_reduces(f_cancel(v_ts), v_fuel - 1); } }
