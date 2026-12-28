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
{
  var g0 := true; /*#4*/
  assert g0; /*#6*/
  (forall v_i: int :: 0 <= v_i < |v_xs| ==> (v_xs[v_i] !in v_xs[(v_i + 1)..]))
}
/*@sound*/ /*#16*/  ghost function f_sound(v_w: T_Raw): (v_result: bool)
{
  var g0 := true; /*#17*/
  assert g0; /*#18*/
  (f_unique(v_w.d_held) && (forall k1: int :: 0 <= k1 < |v_w.d_held| ==> (v_w.d_held[k1] > v_w.d_next)))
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
  /*#55*/ ensures (forall v_s: int :: v_w.d_next <= v_s < v_result.d_next ==> (v_s in (v_w.d_held + [v_seq])))
  /*#56*/ ensures (v_result.d_next !in (v_w.d_held + [v_seq]))
  /*#57*/ ensures (forall k2: int :: 0 <= k2 < |(v_w.d_held + [v_seq])| ==> (((v_w.d_held + [v_seq])[k2] < v_result.d_next) || ((v_w.d_held + [v_seq])[k2] in v_result.d_held)))
  /*#58*/ ensures (forall k3: int :: 0 <= k3 < |v_result.d_held| ==> (v_result.d_held[k3] in (v_w.d_held + [v_seq])))
{
  var g0 := ((v_seq < v_w.d_next) || (v_seq in v_w.d_held)); /*#59*/
  var g1 := ((v_seq >= v_w.d_next) && (v_seq !in v_w.d_held)); /*#60*/
  assert g0 || g1; /*#61*/
  assert !(g0 && g1); /*#62*/
  if g0 then v_w else
  f_drain(v_w.d_next, (v_w.d_held + [v_seq]))
}
/*@drain*/ /*#64*/ /*#63*/ ghost function f_drain(v_next: int, v_held: seq<int>): (v_result: T_Raw)
  /*#65*/ requires f_unique(v_held)
  /*#66*/ requires (forall k4: int :: 0 <= k4 < |v_held| ==> (v_held[k4] > (v_next - 1)))
  /*#67*/ ensures V_Window(v_result)
  /*#68*/ ensures (v_result.d_next >= v_next)
  /*#69*/ ensures (forall v_s: int :: v_next <= v_s < v_result.d_next ==> (v_s in v_held))
  /*#70*/ ensures (v_result.d_next !in v_held)
  /*#71*/ ensures (forall k5: int :: 0 <= k5 < |v_held| ==> ((v_held[k5] < v_result.d_next) || (v_held[k5] in v_result.d_held)))
  /*#72*/ ensures (forall k6: int :: 0 <= k6 < |v_result.d_held| ==> (v_result.d_held[k6] in v_held))
{
  var g0 := (v_next in v_held); /*#73*/
  var g1 := (v_next !in v_held); /*#74*/
  assert g0 || g1; /*#75*/
  assert !(g0 && g1); /*#76*/
  if g0 then f_drain((v_next + 1), f_remove(v_held, v_next)) else
  C_Raw(v_next, v_held)
}
