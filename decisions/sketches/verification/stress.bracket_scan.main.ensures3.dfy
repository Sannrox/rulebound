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
  // added: class 4, use of the lemma at the start of the scan, with the fuel the oracle gets
  assert v_ts[0..] == v_ts;
  assert Opens([]) + f_strip(v_ts) == f_strip(v_ts);
  ScanReduces(v_ts, 0, [], |v_ts|);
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

// added: class 4, the tokens the scanner still has open, outermost first
ghost function Opens(stack: seq<int>): (r: seq<T_Tok>)
  ensures |r| == |stack|
  ensures forall j: int :: 0 <= j < |r| ==> r[j].C_Open?
  ensures |stack| > 0 ==> r[|r| - 1] == C_Open(stack[0])
  decreases |stack|
{
  if |stack| == 0 then [] else Opens(stack[1..]) + [C_Open(stack[0])]
}
// added: class 4, a list of opening tokens has no pair to cancel
lemma CancelOpens(xs: seq<T_Tok>)
  requires forall j: int :: 0 <= j < |xs| ==> xs[j].C_Open?
  ensures f_cancel(xs) == xs
  decreases |xs|
{
  if |xs| >= 2 { CancelOpens(xs[1..]); }
}
// added: class 4, the first pair after a run of opening tokens is the one that cancels
lemma CancelFirstPair(q: seq<T_Tok>, k: int, r: seq<T_Tok>)
  requires forall j: int :: 0 <= j < |q| ==> q[j].C_Open?
  ensures f_cancel(q + [C_Open(k), C_Close(k)] + r) == q + r
  decreases |q|
{
  var xs := q + [C_Open(k), C_Close(k)] + r;
  if |q| == 0 {
    assert xs[2..] == r;
  } else {
    assert xs[1..] == q[1..] + [C_Open(k), C_Close(k)] + r;
    CancelFirstPair(q[1..], k, r);
    assert [xs[0]] + (q[1..] + r) == q + r;
  }
}
// added: class 4, a closing token at n that its left neighbour does not match, after opening tokens only
ghost predicate Stuck(xs: seq<T_Tok>, n: int)
{
  0 <= n < |xs| && xs[n].C_Close?
  && (forall j: int :: 0 <= j < n ==> xs[j].C_Open?)
  && (n > 0 ==> xs[n - 1].a_Open_0 != xs[n].a_Close_0)
}
// added: class 4, cancelling keeps a stuck prefix
lemma CancelKeepsStuck(xs: seq<T_Tok>, n: int)
  requires Stuck(xs, n)
  ensures |f_cancel(xs)| > n && f_cancel(xs)[..n + 1] == xs[..n + 1]
  ensures Stuck(f_cancel(xs), n)
  decreases n
{
  if |xs| >= 2 {
    assert !f_pair(xs[0], xs[1]);
    if n > 0 {
      CancelKeepsStuck(xs[1..], n - 1);
      assert f_cancel(xs) == [xs[0]] + f_cancel(xs[1..]);
      assert f_cancel(xs)[..n + 1] == [xs[0]] + f_cancel(xs[1..])[..n];
      assert xs[..n + 1] == [xs[0]] + xs[1..][..n];
    }
  }
}
// added: class 4, a stuck list never reduces to nothing
lemma StuckNeverReduces(xs: seq<T_Tok>, n: int, fuel: int)
  requires Stuck(xs, n)
  requires fuel >= 0
  ensures !f_reduces(xs, fuel)
  decreases fuel
{
  if fuel > 0 && f_cancel(xs) != xs {
    CancelKeepsStuck(xs, n);
    StuckNeverReduces(f_cancel(xs), n, fuel - 1);
  }
}
// added: class 4, the scanner agrees with the oracle on what is still open followed by the rest of the input
lemma ScanReduces(ts: seq<T_Tok>, i: int, stack: seq<int>, fuel: int)
  requires 0 <= i <= |ts|
  requires fuel >= |stack| + |f_strip(ts[i..])|
  ensures (f_scan(ts, i, stack) == C_Balanced) == f_reduces(Opens(stack) + f_strip(ts[i..]), fuel)
  decreases |ts| - i
{
  var p := Opens(stack);
  var x := p + f_strip(ts[i..]);
  if i == |ts| {
    assert x == p;
    CancelOpens(p);
  } else {
    assert ts[i..][1..] == ts[i + 1..];
    var rest := f_strip(ts[i + 1..]);
    var t := ts[i];
    if t.C_Text? {
      ScanReduces(ts, i + 1, stack, fuel);
    } else if t.C_Open? {
      assert ([t.a_Open_0] + stack)[1..] == stack;
      assert x == Opens([t.a_Open_0] + stack) + rest;
      ScanReduces(ts, i + 1, [t.a_Open_0] + stack, fuel);
    } else {
      var k := t.a_Close_0;
      assert x == p + [C_Close(k)] + rest;
      if |stack| > 0 && stack[0] == k {
        var q := Opens(stack[1..]);
        assert x == q + [C_Open(k), C_Close(k)] + rest;
        CancelFirstPair(q, k, rest);
        ScanReduces(ts, i + 1, stack[1..], fuel - 1);
      } else {
        assert Stuck(x, |p|);
        StuckNeverReduces(x, |p|, fuel);
      }
    }
  }
}
