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
/*@unique*/ /*#2*/  ghost function f_unique(v_xs: seq<int>): (v_result: bool)
{
  var g0 := true; /*#3*/
  assert g0; /*#4*/
  (forall v_i: int :: 0 <= v_i < |v_xs| ==> (v_xs[v_i] !in v_xs[(v_i + 1)..]))
}
/*@sound*/ /*#5*/  ghost function f_sound(v_w: T_Raw): (v_result: bool)
{
  var g0 := true; /*#6*/
  assert g0; /*#7*/
  (f_unique(v_w.d_held) && (var list1 := v_w.d_held; forall k2: int :: 0 <= k2 < |list1| ==> (list1[k2] > v_w.d_next)))
}
/*@remove*/ /*#9*/  ghost function f_remove(v_xs: seq<int>, v_x: int): (v_result: seq<int>)
  /*#10*/ requires (v_x in v_xs)
  /*#11*/ ensures (|v_result| == (|v_xs| - 1))
  /*#12*/ ensures (multiset((v_result + [v_x])) == multiset(v_xs))
  /*#8*/ decreases |v_xs|
{
  var g0 := (v_xs[0] == v_x); /*#13*/
  var g1 := (v_xs[0] != v_x); /*#14*/
  assert g0 || g1; /*#15*/
  assert !(g0 && g1); /*#16*/
  assert |v_xs| > 0 ==> v_xs == [v_xs[0]] + v_xs[1..]; /*#17*/
  if g0 then v_xs[1..] else
  ([v_xs[0]] + f_remove(v_xs[1..], v_x))
}
/*@main*/ /*#18*/  ghost function f_main(v_w: T_Raw, v_seq: int): (v_result: T_Raw)
  /*#19*/ requires V_Window(v_w)
  /*#20*/ ensures V_Window(v_result)
  /*#21*/ ensures (v_result.d_next >= v_w.d_next)
  /*#22*/ ensures (((v_seq < v_w.d_next) || (v_seq in v_w.d_held)) ==> (v_result == v_w))
  /*#23*/ ensures (forall v_s: int :: v_w.d_next <= v_s < v_result.d_next ==> (v_s in (v_w.d_held + [v_seq])))
  /*#24*/ ensures (v_result.d_next !in (v_w.d_held + [v_seq]))
  /*#25*/ ensures (var list3 := (v_w.d_held + [v_seq]); forall k4: int :: 0 <= k4 < |list3| ==> ((list3[k4] < v_result.d_next) || (list3[k4] in v_result.d_held)))
  /*#26*/ ensures (var list5 := v_result.d_held; forall k6: int :: 0 <= k6 < |list5| ==> (list5[k6] in (v_w.d_held + [v_seq])))
{
  var g0 := ((v_seq < v_w.d_next) || (v_seq in v_w.d_held)); /*#27*/
  var g1 := ((v_seq >= v_w.d_next) && (v_seq !in v_w.d_held)); /*#28*/
  assert g0 || g1; /*#29*/
  assert !(g0 && g1); /*#30*/
  if g0 then v_w else
  f_drain(v_w.d_next, (v_w.d_held + [v_seq]))
}
/*@drain*/ /*#32*/ /*#31*/ ghost function f_drain(v_next: int, v_held: seq<int>): (v_result: T_Raw)
  /*#33*/ requires f_unique(v_held)
  /*#34*/ requires (forall k7: int :: 0 <= k7 < |v_held| ==> (v_held[k7] > (v_next - 1)))
  /*#35*/ ensures V_Window(v_result)
  /*#36*/ ensures (v_result.d_next >= v_next)
  /*#37*/ ensures (forall v_s: int :: v_next <= v_s < v_result.d_next ==> (v_s in v_held))
  /*#38*/ ensures (v_result.d_next !in v_held)
  /*#39*/ ensures (forall k8: int :: 0 <= k8 < |v_held| ==> ((v_held[k8] < v_result.d_next) || (v_held[k8] in v_result.d_held)))
  /*#40*/ ensures (var list9 := v_result.d_held; forall k10: int :: 0 <= k10 < |list9| ==> (list9[k10] in v_held))
  // added: class 1, rule length through a call: remove ensures len(result) == len(xs) - 1
  decreases |v_held|
{
  var g0 := (v_next in v_held); /*#41*/
  var g1 := (v_next !in v_held); /*#42*/
  assert g0 || g1; /*#43*/
  assert !(g0 && g1); /*#44*/
  // added: class 2, use of the three facts at the call of remove
  RemoveKeeps(v_held, v_next);
  // added: class 1, rule membership form: a fact over every element of a list is also given for every member
  assert g0 ==> forall y: int :: y in f_remove(v_held, v_next) ==> y in v_held;
  if g0 then f_drain((v_next + 1), f_remove(v_held, v_next)) else
  C_Raw(v_next, v_held)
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
}
