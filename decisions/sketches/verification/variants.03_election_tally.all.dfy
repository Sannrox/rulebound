// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Outcome = C_Winner(a_Winner_0: int) | C_Tied
datatype T_Lead = C_Lead(d_who: int, d_votes: int, d_shared: bool)
/*@count*/ /*#2*/  ghost function f_count(v_ballots: seq<int>, v_c: int): (v_result: int)
  /*#3*/ ensures ((0 <= v_result) && (v_result <= |v_ballots|))
  /*#1*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#4*/
  var g1 := ((|v_ballots| > 0) && (v_ballots[0] == v_c)); /*#5*/
  var g2 := ((|v_ballots| > 0) && (v_ballots[0] != v_c)); /*#6*/
  assert g0 || g1 || g2; /*#7*/
  assert !(g0 && g1); /*#8*/
  assert !(g0 && g2); /*#9*/
  assert !(g1 && g2); /*#10*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#11*/
  if g0 then 0 else
  if g1 then (1 + f_count(v_ballots[1..], v_c)) else
  f_count(v_ballots[1..], v_c)
}
/*@beats_rest*/ /*#12*/  ghost function f_beats_rest(v_ballots: seq<int>, v_w: int, v_k: int): (v_result: bool)
  /*#13*/ requires (v_k >= 0)
{
  var g0 := true; /*#14*/
  assert g0; /*#15*/
  (forall v_c: int :: 0 <= v_c < v_k ==> ((v_c == v_w) || (f_count(v_ballots, v_c) < f_count(v_ballots, v_w))))
}
/*@decided*/ /*#16*/  ghost function f_decided(v_ballots: seq<int>, v_n: int, v_o: T_Outcome): (v_result: bool)
  /*#17*/ requires (v_n > 0)
{
  var s0 := v_o; /*#18*/
  var g0 := s0.C_Winner?; /*#19*/
  var g1 := s0.C_Tied?; /*#20*/
  assert g0 || g1; /*#21*/
  assert !(g0 && g1); /*#22*/
  if g0 then (var v_w := s0.a_Winner_0; (((0 <= v_w) && (v_w < v_n)) && f_beats_rest(v_ballots, v_w, v_n))) else
  (!(exists v_c: int :: 0 <= v_c < v_n && f_beats_rest(v_ballots, v_c, v_n)))
}
/*@zeros*/ /*#24*/  ghost function f_zeros(v_n: int): (v_result: seq<int>)
  /*#25*/ requires (v_n >= 0)
  /*#26*/ ensures (|v_result| == v_n)
  /*#23*/ decreases v_n
{
  var g0 := (v_n == 0); /*#27*/
  var g1 := (v_n > 0); /*#28*/
  assert g0 || g1; /*#29*/
  assert !(g0 && g1); /*#30*/
  if g0 then (var nil1: seq<int> := []; nil1) else
  ([0] + f_zeros((v_n - 1)))
}
/*@bump*/ /*#31*/  ghost function f_bump(v_counts: seq<int>, v_i: int): (v_result: seq<int>)
  /*#32*/ requires ((0 <= v_i) && (v_i < |v_counts|))
  /*#33*/ ensures (|v_result| == |v_counts|)
  /*#34*/ ensures (v_result[v_i] == (v_counts[v_i] + 1))
  /*#35*/ ensures (v_counts[..v_i] == v_result[..v_i])
  /*#36*/ ensures (v_result[(v_i + 1)..] == v_counts[(v_i + 1)..])
{
  var g0 := true; /*#37*/
  assert g0; /*#38*/
  ((v_counts[..v_i] + [(v_counts[v_i] + 1)]) + v_counts[(v_i + 1)..])
}
/*@tally*/ /*#40*/  ghost function f_tally(v_ballots: seq<int>, v_n: int): (v_result: seq<int>)
  /*#41*/ requires (v_n > 0)
  /*#42*/ requires (forall k2: int :: 0 <= k2 < |v_ballots| ==> (0 <= v_ballots[k2] < v_n))
  /*#43*/ ensures (|v_result| == v_n)
  /*#44*/ ensures (forall v_c: int :: 0 <= v_c < v_n ==> (v_result[v_c] == f_count(v_ballots, v_c)))
  /*#39*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#45*/
  var g1 := (|v_ballots| > 0); /*#46*/
  assert g0 || g1; /*#47*/
  assert !(g0 && g1); /*#48*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#49*/
  // added: class 2, use of zeros_are_zero at the call of zeros
  ZerosAll(v_n);
  if g0 then f_zeros(v_n) else
  f_bump(f_tally(v_ballots[1..], v_n), v_ballots[0])
}
/*@lead*/ /*#51*/  ghost function f_lead(v_counts: seq<int>, v_i: int, v_best: T_Lead): (v_result: T_Lead)
  /*#52*/ requires ((0 <= v_i) && (v_i <= |v_counts|))
  /*#50*/ decreases |v_counts| - v_i
{
  var g0 := (v_i == |v_counts|); /*#53*/
  var g1 := ((v_i < |v_counts|) && (v_counts[v_i] > v_best.d_votes)); /*#54*/
  var g2 := ((v_i < |v_counts|) && (v_counts[v_i] == v_best.d_votes)); /*#55*/
  var g3 := ((v_i < |v_counts|) && (v_counts[v_i] < v_best.d_votes)); /*#56*/
  assert g0 || g1 || g2 || g3; /*#57*/
  assert !(g0 && g1); /*#58*/
  assert !(g0 && g2); /*#59*/
  assert !(g1 && g2); /*#60*/
  assert !(g0 && g3); /*#61*/
  assert !(g1 && g3); /*#62*/
  assert !(g2 && g3); /*#63*/
  if g0 then v_best else
  if g1 then f_lead(v_counts, (v_i + 1), C_Lead(v_i, v_counts[v_i], false)) else
  if g2 then f_lead(v_counts, (v_i + 1), v_best.(d_shared := true)) else
  f_lead(v_counts, (v_i + 1), v_best)
}
/*@verdict*/ /*#64*/  ghost function f_verdict(v_l: T_Lead): (v_result: T_Outcome)
{
  var g0 := v_l.d_shared; /*#65*/
  var g1 := (!v_l.d_shared); /*#66*/
  assert g0 || g1; /*#67*/
  assert !(g0 && g1); /*#68*/
  if g0 then C_Tied else
  C_Winner(v_l.d_who)
}
/*@from_counts*/ /*#69*/  ghost function f_from_counts(v_counts: seq<int>): (v_result: T_Outcome)
  /*#70*/ requires (|v_counts| > 0)
{
  var g0 := true; /*#71*/
  assert g0; /*#72*/
  f_verdict(f_lead(v_counts, 1, C_Lead(0, v_counts[0], false)))
}
/*@main*/ /*#73*/  ghost function f_main(v_ballots: seq<int>, v_n: int): (v_result: T_Outcome)
  /*#74*/ requires (v_n > 0)
  /*#75*/ requires (forall k8: int :: 0 <= k8 < |v_ballots| ==> (0 <= v_ballots[k8] < v_n))
  /*#76*/ ensures f_decided(v_ballots, v_n, v_result)
{
  var g0 := true; /*#77*/
  assert g0; /*#78*/
  // added: class 2, use of lead_keeps_top at the arguments from_counts passes to lead
  LeadTop(f_tally(v_ballots, v_n), 1, C_Lead(0, f_tally(v_ballots, v_n)[0], false));
  f_from_counts(f_tally(v_ballots, v_n))
}

// added: class 2, fact zeros_are_zero: all(i in 0..n, zeros(n)[i] == 0). The body is empty.
lemma ZerosAll(n: int)
  requires n >= 0
  ensures forall i: int :: 0 <= i < n ==> f_zeros(n)[i] == 0
{
}

// added: class 2, fact lead_keeps_top: top(counts, i, best) implies top(counts, len(counts), lead(counts, i, best)),
// where top says that best is the first highest tally below i and whether another one equals it. The body is empty.
ghost predicate Top(counts: seq<int>, i: int, l: T_Lead)
  requires 0 <= i <= |counts|
{
  0 <= l.d_who < i && l.d_votes == counts[l.d_who]
  && (forall j: int :: 0 <= j < i ==> counts[j] <= l.d_votes)
  && (l.d_shared == exists j: int :: 0 <= j < i && j != l.d_who && counts[j] == l.d_votes)
}
lemma LeadTop(counts: seq<int>, i: int, best: T_Lead)
  requires 0 <= i <= |counts|
  requires Top(counts, i, best)
  ensures Top(counts, |counts|, f_lead(counts, i, best))
  decreases |counts| - i
{
}
