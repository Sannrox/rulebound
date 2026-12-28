// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Raw = C_Raw(d_next: int, d_held: seq<int>)
/*@Window*/ /*#1*/ ghost predicate V_Window(v_self: T_Raw)
{
  f_sound(v_self)
}
/*@unique*/ /*#3*/  ghost function f_unique(v_xs: seq<int>): (v_result: bool)
  /*#2*/ decreases |v_xs|
{
  var g0 := (|v_xs| == 0); /*#4*/
  var g1 := (|v_xs| > 0); /*#5*/
  assert g0 || g1; /*#6*/
  assert !(g0 && g1); /*#7*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#8*/
  if g0 then true else
  ((v_xs[0] !in v_xs[1..]) && f_unique(v_xs[1..]))
}
/*@all_above*/ /*#10*/  ghost function f_all_above(v_xs: seq<int>, v_bound: int): (v_result: bool)
  /*#9*/ decreases |v_xs|
{
  var g0 := (|v_xs| == 0); /*#11*/
  var g1 := (|v_xs| > 0); /*#12*/
  assert g0 || g1; /*#13*/
  assert !(g0 && g1); /*#14*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#15*/
  if g0 then true else
  ((v_xs[0] > v_bound) && f_all_above(v_xs[1..], v_bound))
}
/*@sound*/ /*#16*/  ghost function f_sound(v_w: T_Raw): (v_result: bool)
{
  var g0 := true; /*#17*/
  assert g0; /*#18*/
  (f_unique(v_w.d_held) && f_all_above(v_w.d_held, v_w.d_next))
}
/*@all_present*/ /*#20*/  ghost function f_all_present(v_xs: seq<int>, v_lo: int, v_hi: int): (v_result: bool)
  /*#21*/ requires (v_lo <= v_hi)
  // added: class 1, rule countdown to a bound: requires lo <= hi. This line replaces the proposed measure v_hi.
  /*#19*/ decreases v_hi - v_lo
{
  var g0 := (v_lo == v_hi); /*#22*/
  var g1 := (v_lo < v_hi); /*#23*/
  assert g0 || g1; /*#24*/
  assert !(g0 && g1); /*#25*/
  if g0 then true else
  (((v_hi - 1) in v_xs) && f_all_present(v_xs, v_lo, (v_hi - 1)))
}
/*@kept*/ /*#27*/  ghost function f_kept(v_xs: seq<int>, v_bound: int, v_ys: seq<int>): (v_result: bool)
  /*#26*/ decreases |v_xs|
{
  var g0 := (|v_xs| == 0); /*#28*/
  var g1 := (|v_xs| > 0); /*#29*/
  assert g0 || g1; /*#30*/
  assert !(g0 && g1); /*#31*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#32*/
  if g0 then true else
  (((v_xs[0] < v_bound) || (v_xs[0] in v_ys)) && f_kept(v_xs[1..], v_bound, v_ys))
}
/*@subset*/ /*#34*/  ghost function f_subset(v_xs: seq<int>, v_ys: seq<int>): (v_result: bool)
  /*#33*/ decreases |v_xs|
{
  var g0 := (|v_xs| == 0); /*#35*/
  var g1 := (|v_xs| > 0); /*#36*/
  assert g0 || g1; /*#37*/
  assert !(g0 && g1); /*#38*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#39*/
  if g0 then true else
  ((v_xs[0] in v_ys) && f_subset(v_xs[1..], v_ys))
}
/*@remove*/ /*#41*/  ghost function f_remove(v_xs: seq<int>, v_x: int): (v_result: seq<int>)
  /*#42*/ requires (v_x in v_xs)
  /*#43*/ ensures (|v_result| == (|v_xs| - 1))
  /*#44*/ ensures (multiset((v_result + [v_x])) == multiset(v_xs))
  /*#40*/ decreases |v_xs|
{
  var g0 := (v_xs[0] == v_x); /*#45*/
  var g1 := (v_xs[0] != v_x); /*#46*/
  assert g0 || g1; /*#47*/
  assert !(g0 && g1); /*#48*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#49*/
  if g0 then v_xs[1..] else
  ([v_xs[0]] + f_remove(v_xs[1..], v_x))
}
/*@main*/ /*#50*/  ghost function f_main(v_w: T_Raw, v_seq: int): (v_result: T_Raw)
  /*#51*/ requires V_Window(v_w)
  /*#52*/ ensures V_Window(v_result)
  /*#53*/ ensures (v_result.d_next >= v_w.d_next)
  /*#54*/ ensures (((v_seq < v_w.d_next) || (v_seq in v_w.d_held)) ==> (v_result == v_w))
  /*#55*/ ensures f_all_present((v_w.d_held + [v_seq]), v_w.d_next, v_result.d_next)
  /*#56*/ ensures (v_result.d_next !in (v_w.d_held + [v_seq]))
  /*#57*/ ensures f_kept((v_w.d_held + [v_seq]), v_result.d_next, v_result.d_held)
  /*#58*/ ensures f_subset(v_result.d_held, (v_w.d_held + [v_seq]))
{
  var g0 := ((v_seq < v_w.d_next) || (v_seq in v_w.d_held)); /*#59*/
  var g1 := ((v_seq >= v_w.d_next) && (v_seq !in v_w.d_held)); /*#60*/
  assert g0 || g1; /*#61*/
  assert !(g0 && g1); /*#62*/
  // added: class 1, rule quantified form, used for all arguments
  UniqueAllAll(); AllAboveAllAll();
  // added: class 1, rule quantified form, used for all arguments
  AllAboveAllAll();
  // added: class 1, rule quantified form, used for all arguments
  KeptAllAll();
  // added: class 1, rule quantified form, used for all arguments
  SubsetAllAll();
  if g0 then v_w else
  f_drain(v_w.d_next, (v_w.d_held + [v_seq]))
}
/*@drain*/ /*#64*/ /*#63*/ ghost function f_drain(v_next: int, v_held: seq<int>): (v_result: T_Raw)
  /*#65*/ requires f_unique(v_held)
  /*#66*/ requires f_all_above(v_held, (v_next - 1))
  /*#67*/ ensures V_Window(v_result)
  /*#68*/ ensures (v_result.d_next >= v_next)
  /*#69*/ ensures f_all_present(v_held, v_next, v_result.d_next)
  /*#70*/ ensures (v_result.d_next !in v_held)
  /*#71*/ ensures f_kept(v_held, v_result.d_next, v_result.d_held)
  /*#72*/ ensures f_subset(v_result.d_held, v_held)
  // added: class 1, rule length through a call: remove ensures len(result) == len(xs) - 1
  decreases |v_held|
{
  var g0 := (v_next in v_held); /*#73*/
  var g1 := (v_next !in v_held); /*#74*/
  assert g0 || g1; /*#75*/
  assert !(g0 && g1); /*#76*/
  // added: class 1, rule quantified form, used for all arguments
  UniqueAllAll(); AllAboveAllAll(); AllPresentAllAll(); KeptAllAll(); SubsetAllAll();
  // added: class 2, use of the three facts at the call of remove
  RemoveKeeps(v_held, v_next);
  // added: class 1, rule membership form: a fact over every element of a list is also given for every member
  assert g0 ==> forall y: int :: y in f_remove(v_held, v_next) ==> y in v_held;
  if g0 then f_drain((v_next + 1), f_remove(v_held, v_next)) else
  C_Raw(v_next, v_held)
}

// added: class 1, rule quantified form (UniqueAll), with rule use for all arguments
lemma UniqueAll(xs: seq<int>)
  ensures f_unique(xs) <==> (forall i: int :: 0 <= i < |xs| ==> xs[i] !in xs[(i + 1)..])
  decreases |xs|
{
}
lemma UniqueAllAll()
  ensures forall xs: seq<int> :: (f_unique(xs) <==> (forall i: int :: 0 <= i < |xs| ==> xs[i] !in xs[(i + 1)..]))
{
  forall xs: seq<int> { UniqueAll(xs); }
}

// added: class 1, rule quantified form (AllAboveAll), with rule use for all arguments
lemma AllAboveAll(xs: seq<int>, bound: int)
  ensures f_all_above(xs, bound) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] > bound)
  decreases |xs|
{
}
lemma AllAboveAllAll()
  ensures forall xs: seq<int>, bound: int :: (f_all_above(xs, bound) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] > bound))
{
  forall xs: seq<int>, bound: int { AllAboveAll(xs, bound); }
}

// added: class 1, rule quantified form (AllPresentAll), with rule use for all arguments
lemma AllPresentAll(xs: seq<int>, lo: int, hi: int)
  requires lo <= hi
  ensures f_all_present(xs, lo, hi) <==> (forall s: int :: lo <= s < hi ==> s in xs)
  decreases hi - lo
{
}
lemma AllPresentAllAll()
  ensures forall xs: seq<int>, lo: int, hi: int :: lo <= hi ==> (f_all_present(xs, lo, hi) <==> (forall s: int :: lo <= s < hi ==> s in xs))
{
  forall xs: seq<int>, lo: int, hi: int | lo <= hi { AllPresentAll(xs, lo, hi); }
}

// added: class 1, rule quantified form (KeptAll), with rule use for all arguments
lemma KeptAll(xs: seq<int>, bound: int, ys: seq<int>)
  ensures f_kept(xs, bound, ys) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] < bound || xs[k] in ys)
  decreases |xs|
{
}
lemma KeptAllAll()
  ensures forall xs: seq<int>, bound: int, ys: seq<int> :: (f_kept(xs, bound, ys) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] < bound || xs[k] in ys))
{
  forall xs: seq<int>, bound: int, ys: seq<int> { KeptAll(xs, bound, ys); }
}

// added: class 1, rule quantified form (SubsetAll), with rule use for all arguments
lemma SubsetAll(xs: seq<int>, ys: seq<int>)
  ensures f_subset(xs, ys) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] in ys)
  decreases |xs|
{
}
lemma SubsetAllAll()
  ensures forall xs: seq<int>, ys: seq<int> :: (f_subset(xs, ys) <==> (forall k: int :: 0 <= k < |xs| ==> xs[k] in ys))
{
  forall xs: seq<int>, ys: seq<int> { SubsetAll(xs, ys); }
}

// added: class 2, three facts about remove on a list without repeats. The body is empty.
//   remove_keeps_unique: unique(xs) and x in xs implies unique(remove(xs, x))
//   remove_takes: unique(xs) and x in xs implies all(y in remove(xs, x), y in xs and y != x)
//   remove_leaves: unique(xs) and x in xs implies all(y in xs, y == x or y in remove(xs, x))
lemma RemoveKeeps(xs: seq<int>, x: int)
  requires f_unique(xs)
  ensures x in xs ==> f_unique(f_remove(xs, x))
  ensures x in xs ==> forall k: int :: 0 <= k < |f_remove(xs, x)| ==> f_remove(xs, x)[k] in xs && f_remove(xs, x)[k] != x
  ensures x in xs ==> forall k: int :: 0 <= k < |xs| ==> xs[k] == x || xs[k] in f_remove(xs, x)
  decreases |xs|
{
  // added: class 1, rule quantified form, used for all arguments
  UniqueAllAll();
}
