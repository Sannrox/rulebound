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
  var g0 := (v_i == |v_ts|); /*#12*/
  var g1 := (v_i < |v_ts|); /*#17*/
  assert g0 || g1; /*#30*/
  assert !(g0 && g1); /*#31*/
  assert |v_stack| > 0 ==> v_stack == [v_stack[0]] + v_stack[1..]; /*#32*/
  if g0 then (
    var g0_0 := (|v_stack| == 0); /*#13*/
    var g0_1 := (|v_stack| > 0); /*#14*/
    assert g0_0 || g0_1; /*#15*/
    assert !(g0_0 && g0_1); /*#16*/
    if g0_0 then C_Balanced else
    C_Unclosed(|v_stack|)
  ) else
  (
    var s1_0 := v_ts[v_i]; /*#18*/
    var g1_0 := s1_0.C_Text?; /*#19*/
    var g1_1 := s1_0.C_Open?; /*#20*/
    var g1_2 := s1_0.C_Close?; /*#21*/
    assert g1_0 || g1_1 || g1_2; /*#26*/
    assert !(g1_0 && g1_1); /*#27*/
    assert !(g1_0 && g1_2); /*#28*/
    assert !(g1_1 && g1_2); /*#29*/
    if g1_0 then f_scan(v_ts, (v_i + 1), v_stack) else
    if g1_1 then (var v_k := s1_0.a_Open_0; f_scan(v_ts, (v_i + 1), ([v_k] + v_stack))) else
    (var v_k := s1_0.a_Close_0;
      var g1_2_0 := ((|v_stack| > 0) && (v_stack[0] == v_k)); /*#22*/
      var g1_2_1 := ((|v_stack| == 0) || (v_stack[0] != v_k)); /*#23*/
      assert g1_2_0 || g1_2_1; /*#24*/
      assert !(g1_2_0 && g1_2_1); /*#25*/
      if g1_2_0 then f_scan(v_ts, (v_i + 1), v_stack[1..]) else
      C_Mismatch(v_i)
    )
  )
}
/*@kind*/ /*#33*/  ghost function f_kind(v_t: T_Tok): (v_result: int)
{
  var s0 := v_t; /*#34*/
  var g0 := s0.C_Open?; /*#35*/
  var g1 := s0.C_Close?; /*#36*/
  var g2 := s0.C_Text?; /*#37*/
  assert g0 || g1 || g2; /*#38*/
  assert !(g0 && g1); /*#39*/
  assert !(g0 && g2); /*#40*/
  assert !(g1 && g2); /*#41*/
  if g0 then (var v_k := s0.a_Open_0; v_k) else
  if g1 then (var v_k := s0.a_Close_0; v_k) else
  (-1)
}
/*@located*/ /*#42*/  ghost function f_located(v_ts: seq<T_Tok>, v_v: T_Verdict): (v_result: bool)
{
  var s0 := v_v; /*#43*/
  var g0 := s0.C_Balanced?; /*#44*/
  var g1 := s0.C_Mismatch?; /*#45*/
  var g2 := s0.C_Unclosed?; /*#46*/
  assert g0 || g1 || g2; /*#47*/
  assert !(g0 && g1); /*#48*/
  assert !(g0 && g2); /*#49*/
  assert !(g1 && g2); /*#50*/
  if g0 then true else
  if g1 then (var v_p := s0.a_Mismatch_0; (((0 <= v_p) && (v_p < |v_ts|)) && v_ts[v_p].C_Close?)) else
  (var v_n := s0.a_Unclosed_0; (v_n > 0))
}
/*@fits*/ /*#51*/  ghost function f_fits(v_ts: seq<T_Tok>, v_d: int, v_v: T_Verdict): (v_result: bool)
{
  var s0 := v_v; /*#52*/
  var g0 := s0.C_Balanced?; /*#53*/
  var g1 := s0.C_Unclosed?; /*#54*/
  var g2 := s0.C_Mismatch?; /*#55*/
  assert g0 || g1 || g2; /*#56*/
  assert !(g0 && g1); /*#57*/
  assert !(g0 && g2); /*#58*/
  assert !(g1 && g2); /*#59*/
  if g0 then (((v_d + f_net(v_ts)) == 0) && f_never_negative(v_ts, v_d)) else
  if g1 then (var v_n := s0.a_Unclosed_0; ((((v_d + f_net(v_ts)) == v_n) && (v_n > 0)) && f_never_negative(v_ts, v_d))) else
  true
}
/*@delta*/ /*#60*/  ghost function f_delta(v_t: T_Tok): (v_result: int)
{
  var s0 := v_t; /*#61*/
  var g0 := s0.C_Open?; /*#62*/
  var g1 := s0.C_Close?; /*#63*/
  var g2 := s0.C_Text?; /*#64*/
  assert g0 || g1 || g2; /*#65*/
  assert !(g0 && g1); /*#66*/
  assert !(g0 && g2); /*#67*/
  assert !(g1 && g2); /*#68*/
  if g0 then 1 else
  if g1 then (-1) else
  0
}
/*@net*/ /*#70*/  ghost function f_net(v_ts: seq<T_Tok>): (v_result: int)
  /*#69*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#71*/
  var g1 := (|v_ts| > 0); /*#72*/
  assert g0 || g1; /*#73*/
  assert !(g0 && g1); /*#74*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#75*/
  if g0 then 0 else
  (f_delta(v_ts[0]) + f_net(v_ts[1..]))
}
/*@never_negative*/ /*#77*/  ghost function f_never_negative(v_ts: seq<T_Tok>, v_d: int): (v_result: bool)
  /*#76*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#78*/
  var g1 := (|v_ts| > 0); /*#79*/
  assert g0 || g1; /*#80*/
  assert !(g0 && g1); /*#81*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#82*/
  if g0 then true else
  (((v_d + f_delta(v_ts[0])) >= 0) && f_never_negative(v_ts[1..], (v_d + f_delta(v_ts[0]))))
}
/*@nested*/ /*#83*/  ghost function f_nested(v_ts: seq<T_Tok>): (v_result: bool)
{
  var g0 := true; /*#84*/
  assert g0; /*#85*/
  f_reduces(f_strip(v_ts), |v_ts|)
}
/*@strip*/ /*#87*/  ghost function f_strip(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#88*/ ensures (|v_result| <= |v_ts|)
  /*#86*/ decreases |v_ts|
{
  var g0 := (|v_ts| == 0); /*#89*/
  var g1 := (|v_ts| > 0); /*#90*/
  assert g0 || g1; /*#95*/
  assert !(g0 && g1); /*#96*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#97*/
  if g0 then (var nil6: seq<T_Tok> := []; nil6) else
  (
    var g1_0 := (v_ts[0] == C_Text); /*#91*/
    var g1_1 := (v_ts[0] != C_Text); /*#92*/
    assert g1_0 || g1_1; /*#93*/
    assert !(g1_0 && g1_1); /*#94*/
    if g1_0 then f_strip(v_ts[1..]) else
    ([v_ts[0]] + f_strip(v_ts[1..]))
  )
}
/*@pair*/ /*#98*/  ghost function f_pair(v_a: T_Tok, v_b: T_Tok): (v_result: bool)
{
  var g0 := true; /*#99*/
  assert g0; /*#100*/
  ((v_a.C_Open? && v_b.C_Close?) && (f_kind(v_a) == f_kind(v_b)))
}
/*@cancel*/ /*#102*/  ghost function f_cancel(v_ts: seq<T_Tok>): (v_result: seq<T_Tok>)
  /*#103*/ ensures (|v_result| <= |v_ts|)
  /*#101*/ decreases |v_ts|
{
  var g0 := (|v_ts| < 2); /*#104*/
  var g1 := (|v_ts| >= 2); /*#105*/
  assert g0 || g1; /*#110*/
  assert !(g0 && g1); /*#111*/
  assert |v_ts| > 0 ==> v_ts == [v_ts[0]] + v_ts[1..]; /*#112*/
  if g0 then v_ts else
  (
    var g1_0 := f_pair(v_ts[0], v_ts[1]); /*#106*/
    var g1_1 := (!f_pair(v_ts[0], v_ts[1])); /*#107*/
    assert g1_0 || g1_1; /*#108*/
    assert !(g1_0 && g1_1); /*#109*/
    if g1_0 then v_ts[2..] else
    ([v_ts[0]] + f_cancel(v_ts[1..]))
  )
}
/*@reduces*/ /*#114*/  ghost function f_reduces(v_ts: seq<T_Tok>, v_fuel: int): (v_result: bool)
  /*#115*/ requires (v_fuel >= 0)
  /*#113*/ decreases v_fuel
{
  var g0 := (v_fuel == 0); /*#116*/
  var g1 := (v_fuel > 0); /*#117*/
  assert g0 || g1; /*#122*/
  assert !(g0 && g1); /*#123*/
  if g0 then (|v_ts| == 0) else
  (
    var g1_0 := (f_cancel(v_ts) == v_ts); /*#118*/
    var g1_1 := (f_cancel(v_ts) != v_ts); /*#119*/
    assert g1_0 || g1_1; /*#120*/
    assert !(g1_0 && g1_1); /*#121*/
    if g1_0 then (|v_ts| == 0) else
    f_reduces(f_cancel(v_ts), (v_fuel - 1))
  )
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
