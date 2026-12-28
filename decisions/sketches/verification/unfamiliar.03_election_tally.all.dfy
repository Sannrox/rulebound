// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Outcome = C_Winner(a_Winner_0: int) | C_Tied
datatype T_Lead = C_Lead(d_who: int, d_votes: int, d_shared: bool)
/*@valid*/ /*#2*/  ghost function f_valid(v_ballots: seq<int>, v_n: int): (v_result: bool)
  /*#1*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#3*/
  var g1 := (|v_ballots| > 0); /*#4*/
  assert g0 || g1; /*#5*/
  assert !(g0 && g1); /*#6*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#7*/
  if g0 then true else
  (((0 <= v_ballots[0]) && (v_ballots[0] < v_n)) && f_valid(v_ballots[1..], v_n))
}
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
  /*#19*/ decreases v_k
{
  var g0 := (v_k == 0); /*#22*/
  var g1 := (v_k > 0); /*#23*/
  assert g0 || g1; /*#24*/
  assert !(g0 && g1); /*#25*/
  if g0 then true else
  ((((v_k - 1) == v_w) || (f_count(v_ballots, (v_k - 1)) < f_count(v_ballots, v_w))) && f_beats_rest(v_ballots, v_w, (v_k - 1)))
}
/*@some_winner*/ /*#27*/  ghost function f_some_winner(v_ballots: seq<int>, v_n: int, v_k: int): (v_result: bool)
  /*#28*/ requires ((0 <= v_k) && (v_k <= v_n))
  /*#26*/ decreases v_k
{
  var g0 := (v_k == 0); /*#29*/
  var g1 := (v_k > 0); /*#30*/
  assert g0 || g1; /*#31*/
  assert !(g0 && g1); /*#32*/
  if g0 then false else
  (f_beats_rest(v_ballots, (v_k - 1), v_n) || f_some_winner(v_ballots, v_n, (v_k - 1)))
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
  (!f_some_winner(v_ballots, v_n, v_n))
}
/*@agrees*/ /*#41*/  ghost function f_agrees(v_ballots: seq<int>, v_counts: seq<int>, v_k: int): (v_result: bool)
  /*#42*/ requires ((0 <= v_k) && (v_k <= |v_counts|))
  /*#40*/ decreases v_k
{
  var g0 := (v_k == 0); /*#43*/
  var g1 := (v_k > 0); /*#44*/
  assert g0 || g1; /*#45*/
  assert !(g0 && g1); /*#46*/
  if g0 then true else
  ((v_counts[(v_k - 1)] == f_count(v_ballots, (v_k - 1))) && f_agrees(v_ballots, v_counts, (v_k - 1)))
}
/*@zeros*/ /*#48*/  ghost function f_zeros(v_n: int): (v_result: seq<int>)
  /*#49*/ requires (v_n >= 0)
  /*#50*/ ensures (|v_result| == v_n)
  /*#47*/ decreases v_n
{
  var g0 := (v_n == 0); /*#51*/
  var g1 := (v_n > 0); /*#52*/
  assert g0 || g1; /*#53*/
  assert !(g0 && g1); /*#54*/
  if g0 then (var nil1: seq<int> := []; nil1) else
  ([0] + f_zeros((v_n - 1)))
}
/*@same_prefix*/ /*#56*/  ghost function f_same_prefix(v_xs: seq<int>, v_ys: seq<int>, v_k: int): (v_result: bool)
  /*#57*/ requires (((0 <= v_k) && (v_k <= |v_xs|)) && (v_k <= |v_ys|))
  /*#55*/ decreases v_k
{
  var g0 := (v_k == 0); /*#58*/
  var g1 := (v_k > 0); /*#59*/
  assert g0 || g1; /*#60*/
  assert !(g0 && g1); /*#61*/
  if g0 then true else
  ((v_xs[(v_k - 1)] == v_ys[(v_k - 1)]) && f_same_prefix(v_xs, v_ys, (v_k - 1)))
}
/*@bump*/ /*#63*/  ghost function f_bump(v_counts: seq<int>, v_i: int): (v_result: seq<int>)
  /*#64*/ requires ((0 <= v_i) && (v_i < |v_counts|))
  /*#65*/ ensures (|v_result| == |v_counts|)
  /*#66*/ ensures (v_result[v_i] == (v_counts[v_i] + 1))
  /*#67*/ ensures f_same_prefix(v_counts, v_result, v_i)
  /*#68*/ ensures (v_result[(v_i + 1)..] == v_counts[(v_i + 1)..])
  /*#62*/ decreases |v_counts|
{
  var g0 := (v_i == 0); /*#69*/
  var g1 := (v_i > 0); /*#70*/
  assert g0 || g1; /*#71*/
  assert !(g0 && g1); /*#72*/
  assert |v_counts| > 0 ==> v_counts == [v_counts[0]] + v_counts[1..]; /*#73*/
  // added: class 1, rule quantified form, used for all arguments
  SamePrefixAllAll();
  if g0 then ([(v_counts[0] + 1)] + v_counts[1..]) else
  ([v_counts[0]] + f_bump(v_counts[1..], (v_i - 1)))
}
/*@tally*/ /*#75*/  ghost function f_tally(v_ballots: seq<int>, v_n: int): (v_result: seq<int>)
  /*#76*/ requires (v_n > 0)
  /*#77*/ requires f_valid(v_ballots, v_n)
  /*#78*/ ensures (|v_result| == v_n)
  /*#79*/ ensures f_agrees(v_ballots, v_result, v_n)
  /*#74*/ decreases |v_ballots|
{
  var g0 := (|v_ballots| == 0); /*#80*/
  var g1 := (|v_ballots| > 0); /*#81*/
  assert g0 || g1; /*#82*/
  assert !(g0 && g1); /*#83*/
  assert |v_ballots| > 0 ==> v_ballots == [v_ballots[0]] + v_ballots[1..]; /*#84*/
  // added: class 1, rule quantified form, used for all arguments
  ValidAllAll(); AgreesAllAll(); SamePrefixAllAll();
  // added: class 2, use of zeros_are_zero at the call of zeros
  ZerosAll(v_n);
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
  /*#110*/ requires f_valid(v_ballots, v_n)
  /*#111*/ ensures f_decided(v_ballots, v_n, v_result)
{
  var g0 := true; /*#112*/
  assert g0; /*#113*/
  // added: class 1, rule quantified form, used for all arguments
  ValidAllAll(); AgreesAllAll(); BeatsRestAllAll(); SomeWinnerSomeAll();
  // added: class 2, use of lead_keeps_top at the arguments from_counts passes to lead
  LeadTop(f_tally(v_ballots, v_n), 1, C_Lead(0, f_tally(v_ballots, v_n)[0], false));
  f_from_counts(f_tally(v_ballots, v_n))
}

// added: class 1, rule quantified form (SamePrefixAll), with rule use for all arguments
lemma SamePrefixAll(xs: seq<int>, ys: seq<int>, k: int)
  requires 0 <= k <= |xs| && k <= |ys|
  ensures f_same_prefix(xs, ys, k) <==> (forall j: int :: 0 <= j < k ==> xs[j] == ys[j])
  decreases k
{
}
lemma SamePrefixAllAll()
  ensures forall xs: seq<int>, ys: seq<int>, k: int :: 0 <= k <= |xs| && k <= |ys| ==> (f_same_prefix(xs, ys, k) <==> (forall j: int :: 0 <= j < k ==> xs[j] == ys[j]))
{
  forall xs: seq<int>, ys: seq<int>, k: int | 0 <= k <= |xs| && k <= |ys| { SamePrefixAll(xs, ys, k); }
}

// added: class 1, rule quantified form (ValidAll), with rule use for all arguments
lemma ValidAll(ballots: seq<int>, n: int)
  ensures f_valid(ballots, n) <==> (forall k: int :: 0 <= k < |ballots| ==> 0 <= ballots[k] < n)
  decreases |ballots|
{
}
lemma ValidAllAll()
  ensures forall ballots: seq<int>, n: int :: (f_valid(ballots, n) <==> (forall k: int :: 0 <= k < |ballots| ==> 0 <= ballots[k] < n))
{
  forall ballots: seq<int>, n: int { ValidAll(ballots, n); }
}

// added: class 1, rule quantified form (AgreesAll), with rule use for all arguments
ghost predicate AgreesAllForm(ballots: seq<int>, counts: seq<int>, k: int)
  requires 0 <= k <= |counts|
{
  (forall c: int :: 0 <= c < k ==> counts[c] == f_count(ballots, c))
}
lemma AgreesAll(ballots: seq<int>, counts: seq<int>, k: int)
  requires 0 <= k <= |counts|
  ensures f_agrees(ballots, counts, k) <==> AgreesAllForm(ballots, counts, k)
  decreases k
{
}
lemma AgreesAllAll()
  ensures forall ballots: seq<int>, counts: seq<int>, k: int :: 0 <= k <= |counts| ==> (f_agrees(ballots, counts, k) <==> AgreesAllForm(ballots, counts, k))
{
  forall ballots: seq<int>, counts: seq<int>, k: int | 0 <= k <= |counts| { AgreesAll(ballots, counts, k); }
}

// added: class 2, fact zeros_are_zero: all(i in 0..n, zeros(n)[i] == 0). The body is empty.
lemma ZerosAll(n: int)
  requires n >= 0
  ensures forall i: int :: 0 <= i < n ==> f_zeros(n)[i] == 0
{
}

// added: class 1, rule quantified form (BeatsRestAll), with rule use for all arguments
ghost predicate BeatsRestAllForm(ballots: seq<int>, w: int, k: int)
  requires k >= 0
{
  (forall c: int :: 0 <= c < k ==> c == w || f_count(ballots, c) < f_count(ballots, w))
}
lemma BeatsRestAll(ballots: seq<int>, w: int, k: int)
  requires k >= 0
  ensures f_beats_rest(ballots, w, k) <==> BeatsRestAllForm(ballots, w, k)
  decreases k
{
  if k > 0 { BeatsRestAll(ballots, w, k - 1); }
}
lemma BeatsRestAllAll()
  ensures forall ballots: seq<int>, w: int, k: int :: k >= 0 ==> (f_beats_rest(ballots, w, k) <==> BeatsRestAllForm(ballots, w, k))
{
  forall ballots: seq<int>, w: int, k: int | k >= 0 { BeatsRestAll(ballots, w, k); }
}

// added: class 1, rule quantified form (SomeWinnerSome), with rule use for all arguments
ghost predicate SomeWinnerSomeForm(ballots: seq<int>, n: int, k: int)
  requires 0 <= k <= n
{
  (exists c: int :: 0 <= c < k && f_beats_rest(ballots, c, n))
}
lemma SomeWinnerSome(ballots: seq<int>, n: int, k: int)
  requires 0 <= k <= n
  ensures f_some_winner(ballots, n, k) <==> SomeWinnerSomeForm(ballots, n, k)
  decreases k
{
  if k > 0 { SomeWinnerSome(ballots, n, k - 1); }
}
lemma SomeWinnerSomeAll()
  ensures forall ballots: seq<int>, n: int, k: int :: 0 <= k <= n ==> (f_some_winner(ballots, n, k) <==> SomeWinnerSomeForm(ballots, n, k))
{
  forall ballots: seq<int>, n: int, k: int | 0 <= k <= n { SomeWinnerSome(ballots, n, k); }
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
