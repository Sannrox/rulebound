// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Outcome = C_Winner(a_Winner_0: int) | C_Tied
datatype T_Lead = C_Lead(d_who: int, d_votes: int, d_shared: bool)
/*@count*/ /*#9*/  ghost function f_count(v_ballots: seq<int>, v_c: int): (v_result: int)
  /*#10*/ ensures ((0 <= v_result) && (v_result <= |v_ballots|))
  /*#8*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#11*/
  var g1 := ((|v_ballots| > 0) && (v_ballots[0] == v_c)); /*#12*/
  var g2 := ((|v_ballots| > 0) && (v_ballots[0] != v_c)); /*#13*/
  assert g0 || g1 || g2; /*#14*/
  assert !(g0 && g1); /*#15*/
  assert !(g0 && g2); /*#16*/
  assert !(g1 && g2); /*#17*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#18*/
  if g0 then 0 else
  if g1 then (1 + f_count(v_ballots[1..], v_c)) else
  f_count(v_ballots[1..], v_c)
}
/*@beats_rest*/ /*#20*/  ghost function f_beats_rest(v_ballots: seq<int>, v_w: int, v_k: int): (v_result: bool)
  /*#21*/ requires (v_k >= 0)
{
  var g0 := true; /*#22*/
  assert g0; /*#24*/
  (forall v_c: int :: 0 <= v_c < v_k ==> ((v_c == v_w) || (f_count(v_ballots, v_c) < f_count(v_ballots, v_w))))
}
/*@decided*/ /*#33*/  ghost function f_decided(v_ballots: seq<int>, v_n: int, v_o: T_Outcome): (v_result: bool)
  /*#34*/ requires (v_n > 0)
{
  var s0 := v_o; /*#35*/
  var g0 := s0.C_Winner?; /*#36*/
  var g1 := s0.C_Tied?; /*#37*/
  assert g0 || g1; /*#38*/
  assert !(g0 && g1); /*#39*/
  if g0 then (var v_w := s0.a_Winner_0; (((0 <= v_w) && (v_w < v_n)) && f_beats_rest(v_ballots, v_w, v_n))) else
  (!(exists v_c: int :: 0 <= v_c < v_n && f_beats_rest(v_ballots, v_c, v_n)))
}
/*@zeros*/ /*#48*/  ghost function f_zeros(v_n: int): (v_result: seq<int>)
  /*#49*/ requires (v_n >= 0)
  /*#50*/ ensures (|v_result| == v_n)
  ensures (forall k9: int :: 0 <= k9 < |v_result| ==> (v_result[k9] == 0))
  /*#47*/ decreases v_n
{
  var g0 := (v_n == 0); /*#51*/
  var g1 := (v_n > 0); /*#52*/
  assert g0 || g1; /*#53*/
  assert !(g0 && g1); /*#54*/
  if g0 then (var nil1: seq<int> := []; nil1) else
  ([0] + f_zeros((v_n - 1)))
}
/*@bump*/ /*#63*/  ghost function f_bump(v_counts: seq<int>, v_i: int): (v_result: seq<int>)
  /*#64*/ requires ((0 <= v_i) && (v_i < |v_counts|))
  /*#65*/ ensures (|v_result| == |v_counts|)
  /*#66*/ ensures (v_result[v_i] == (v_counts[v_i] + 1))
  /*#67*/ ensures (v_counts[..v_i] == v_result[..v_i])
  /*#68*/ ensures (v_result[(v_i + 1)..] == v_counts[(v_i + 1)..])
{
  var g0 := true; /*#69*/
  assert g0; /*#71*/
  ((v_counts[..v_i] + [(v_counts[v_i] + 1)]) + v_counts[(v_i + 1)..])
}
/*@tally*/ /*#75*/  ghost function f_tally(v_ballots: seq<int>, v_n: int): (v_result: seq<int>)
  /*#76*/ requires (v_n > 0)
  /*#77*/ requires (forall k1: int :: 0 <= k1 < |v_ballots| ==> ((0 <= v_ballots[k1]) && (v_ballots[k1] < v_n)))
  /*#78*/ ensures (|v_result| == v_n)
  /*#79*/ ensures (forall v_c: int :: 0 <= v_c < v_n ==> (v_result[v_c] == f_count(v_ballots, v_c)))
  /*#74*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#80*/
  var g1 := (|v_ballots| > 0); /*#81*/
  assert g0 || g1; /*#82*/
  assert !(g0 && g1); /*#83*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#84*/
  if g0 then f_zeros(v_n) else
  f_bump(f_tally(v_ballots[1..], v_n), v_ballots[0])
}
/*@lead*/ /*#86*/  ghost function f_lead(v_counts: seq<int>, v_i: int, v_best: T_Lead): (v_result: T_Lead)
  /*#87*/ requires ((0 <= v_i) && (v_i <= |v_counts|))
  /*#85*/ decreases |v_counts| - v_i
{
  var g0 := (v_i == |v_counts|); /*#88*/
  var g1 := ((v_i < |v_counts|) && (v_counts[v_i] > v_best.d_votes)); /*#89*/
  var g2 := ((v_i < |v_counts|) && (v_counts[v_i] == v_best.d_votes)); /*#90*/
  var g3 := ((v_i < |v_counts|) && (v_counts[v_i] < v_best.d_votes)); /*#91*/
  assert g0 || g1 || g2 || g3; /*#92*/
  assert !(g0 && g1); /*#93*/
  assert !(g0 && g2); /*#94*/
  assert !(g1 && g2); /*#95*/
  assert !(g0 && g3); /*#96*/
  assert !(g1 && g3); /*#97*/
  assert !(g2 && g3); /*#98*/
  if g0 then v_best else
  if g1 then f_lead(v_counts, (v_i + 1), C_Lead(v_i, v_counts[v_i], false)) else
  if g2 then f_lead(v_counts, (v_i + 1), v_best.(d_shared := true)) else
  f_lead(v_counts, (v_i + 1), v_best)
}
/*@verdict*/ /*#99*/  ghost function f_verdict(v_l: T_Lead): (v_result: T_Outcome)
{
  var g0 := v_l.d_shared; /*#100*/
  var g1 := (!v_l.d_shared); /*#101*/
  assert g0 || g1; /*#102*/
  assert !(g0 && g1); /*#103*/
  if g0 then C_Tied else
  C_Winner(v_l.d_who)
}
/*@from_counts*/ /*#104*/  ghost function f_from_counts(v_counts: seq<int>): (v_result: T_Outcome)
  /*#105*/ requires (|v_counts| > 0)
{
  var g0 := true; /*#106*/
  assert g0; /*#107*/
  f_verdict(f_lead(v_counts, 1, C_Lead(0, v_counts[0], false)))
}
/*@main*/ /*#108*/  ghost function f_main(v_ballots: seq<int>, v_n: int): (v_result: T_Outcome)
  /*#109*/ requires (v_n > 0)
  /*#110*/ requires (forall k2: int :: 0 <= k2 < |v_ballots| ==> ((0 <= v_ballots[k2]) && (v_ballots[k2] < v_n)))
  /*#111*/ ensures f_decided(v_ballots, v_n, v_result)
{
  var g0 := true; /*#112*/
  assert g0; /*#113*/
  f_from_counts(f_tally(v_ballots, v_n))
}
