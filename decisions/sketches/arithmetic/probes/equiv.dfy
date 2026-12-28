// Do the removed helpers compute what the operators compute? Helper text is copied from the
// emitted originals, renamed per program. The lemmas are checks of the rewrite, not hints.

ghost predicate V_Floor(v_self: int) { ((v_self >= 0) && (v_self <= 40)) }
ghost predicate V_Digit(v_self: int) { ((v_self >= 0) && (v_self <= 9)) }

/*@rem*/ /*#3*/ /*#2*/ ghost function cal_rem(v_a: int, v_b: int): (v_result: int)
  /*#4*/ requires ((v_a >= 0) && (v_b > 0))
  /*#5*/ ensures ((0 <= v_result) && (v_result < v_b))
  /*#6*/ ensures ((v_a < v_b) ==> (v_result == v_a))
{
  var g0 := (v_a < v_b); /*#7*/
  var g1 := (v_a >= v_b); /*#8*/
  assert g0 || g1; /*#9*/
  assert !(g0 && g1); /*#10*/
  if g0 then v_a else
  cal_rem((v_a - v_b), v_b)
}

/*@times*/ /*#3*/  ghost function park_times(v_n: int, v_k: int): (v_result: int)
  /*#4*/ requires ((v_n >= 0) && (v_k >= 0))
  /*#5*/ ensures (v_result >= 0)
  /*#6*/ ensures ((v_n == 0) ==> (v_result == 0))
  /*#7*/ ensures ((v_n > 0) ==> (v_result >= v_k))
  /*#2*/ decreases v_n
{
  var g0 := (v_n == 0); /*#8*/
  var g1 := (v_n > 0); /*#9*/
  assert g0 || g1; /*#10*/
  assert !(g0 && g1); /*#11*/
  if g0 then 0 else
  (v_k + park_times((v_n - 1), v_k))
}

/*@started_hours*/ /*#13*/  ghost function park_started_hours(v_minutes: int): (v_result: int)
  /*#14*/ requires (v_minutes >= 0)
  /*#15*/ ensures (v_result >= 0)
  /*#16*/ ensures ((v_result == 0) == (v_minutes == 0))
  /*#12*/ decreases v_minutes
{
  var g0 := (v_minutes == 0); /*#17*/
  var g1 := ((v_minutes > 0) && (v_minutes <= 60)); /*#18*/
  var g2 := (v_minutes > 60); /*#19*/
  assert g0 || g1 || g2; /*#20*/
  assert !(g0 && g1); /*#21*/
  assert !(g0 && g2); /*#22*/
  assert !(g1 && g2); /*#23*/
  if g0 then 0 else
  if g1 then 1 else
  (1 + park_started_hours((v_minutes - 60)))
}

/*@least*/ /*#24*/  ghost function park_least(v_a: int, v_b: int): (v_result: int)
  /*#25*/ ensures ((v_result <= v_a) && (v_result <= v_b))
  /*#26*/ ensures ((v_result == v_a) || (v_result == v_b))
{
  var g0 := (v_a <= v_b); /*#27*/
  var g1 := (v_a > v_b); /*#28*/
  assert g0 || g1; /*#29*/
  assert !(g0 && g1); /*#30*/
  if g0 then v_a else
  v_b
}

/*@times*/ /*#39*/  ghost function crate_times(v_a: int, v_b: int): (v_result: int)
  /*#40*/ requires (v_a >= 0)
  /*#41*/ requires (v_b >= 0)
  /*#42*/ ensures (v_result >= 0)
  /*#43*/ ensures ((v_b == 0) ==> (v_result == 0))
  /*#44*/ ensures ((v_b > 0) ==> (v_result >= v_a))
  /*#45*/ ensures ((v_a > 0) ==> (v_result >= v_b))
  /*#38*/ decreases v_b
{
  var g0 := (v_b == 0); /*#46*/
  var g1 := (v_b > 0); /*#47*/
  assert g0 || g1; /*#48*/
  assert !(g0 && g1); /*#49*/
  if g0 then 0 else
  (v_a + crate_times(v_a, (v_b - 1)))
}

/*@share*/ /*#51*/ /*#50*/ ghost function crate_share(v_items: int, v_crate_count: int): (v_result: int)
  /*#52*/ requires (v_items >= 0)
  /*#53*/ requires (v_crate_count > 0)
  /*#54*/ ensures (v_result >= 0)
  /*#55*/ ensures (crate_times(v_crate_count, v_result) <= v_items)
  /*#56*/ ensures (v_items < crate_times(v_crate_count, (v_result + 1)))
{
  var g0 := (v_items < v_crate_count); /*#57*/
  var g1 := (v_items >= v_crate_count); /*#58*/
  assert g0 || g1; /*#59*/
  assert !(g0 && g1); /*#60*/
  if g0 then 0 else
  (1 + crate_share((v_items - v_crate_count), v_crate_count))
}

/*@least*/ /*#98*/  ghost function lift_least(v_a: int, v_b: int): (v_result: int)
  /*#99*/ requires V_Floor(v_a)
  /*#100*/ requires V_Floor(v_b)
  /*#101*/ ensures V_Floor(v_result)
{
  var g0 := (v_a <= v_b); /*#102*/
  var g1 := (v_a > v_b); /*#103*/
  assert g0 || g1; /*#104*/
  assert !(g0 && g1); /*#105*/
  if g0 then v_a else
  v_b
}

/*@most*/ /*#106*/  ghost function lift_most(v_a: int, v_b: int): (v_result: int)
  /*#107*/ requires V_Floor(v_a)
  /*#108*/ requires V_Floor(v_b)
  /*#109*/ ensures V_Floor(v_result)
{
  var g0 := (v_a >= v_b); /*#110*/
  var g1 := (v_a < v_b); /*#111*/
  assert g0 || g1; /*#112*/
  assert !(g0 && g1); /*#113*/
  if g0 then v_a else
  v_b
}

/*@mod10*/ /*#69*/  ghost function parcel_mod10(v_n: int): (v_result: int)
  /*#70*/ requires (v_n >= 0)
  /*#71*/ ensures V_Digit(v_result)
  /*#72*/ ensures (v_result <= v_n)
  /*#68*/ decreases v_n
{
  var g0 := (v_n < 10); /*#73*/
  var g1 := (v_n >= 10); /*#74*/
  assert g0 || g1; /*#75*/
  assert !(g0 && g1); /*#76*/
  if g0 then v_n else
  parcel_mod10((v_n - 10))
}

/*@odd*/ /*#78*/  ghost function parcel_odd(v_n: int): (v_result: bool)
  /*#79*/ requires (v_n >= 0)
  /*#77*/ decreases v_n
{
  var g0 := (v_n == 0); /*#80*/
  var g1 := (v_n == 1); /*#81*/
  var g2 := (v_n >= 2); /*#82*/
  assert g0 || g1 || g2; /*#83*/
  assert !(g0 && g1); /*#84*/
  assert !(g0 && g2); /*#85*/
  assert !(g1 && g2); /*#86*/
  if g0 then false else
  if g1 then true else
  parcel_odd((v_n - 2))
}


lemma ParkTimesIsStar(n: int, k: int) requires n >= 0 && k >= 0 ensures park_times(n, k) == n * k {}
lemma StartedHoursIsCeil(m: int) requires m >= 0 ensures park_started_hours(m) == (m + 59) / 60 {}
lemma ParkLeastIsMin(a: int, b: int) ensures park_least(a, b) == (if a <= b then a else b) {}
lemma CrateTimesIsStar(a: int, b: int) requires a >= 0 && b >= 0 ensures crate_times(a, b) == a * b {}
lemma LiftLeastIsMin(a: int, b: int) requires V_Floor(a) && V_Floor(b) ensures lift_least(a, b) == (if a <= b then a else b) {}
lemma LiftMostIsMax(a: int, b: int) requires V_Floor(a) && V_Floor(b) ensures lift_most(a, b) == (if a >= b then a else b) {}
lemma Mod10IsPercent(n: int) requires n >= 0 ensures parcel_mod10(n) == n % 10 {}
lemma OddIsPercent(n: int) requires n >= 0 ensures parcel_odd(n) == (n % 2 == 1) {}
// The divisors the programs actually use.
lemma RemLit4(a: int) requires a >= 0 ensures cal_rem(a, 4) == a % 4 {}
lemma RemLit100(a: int) requires a >= 0 ensures cal_rem(a, 100) == a % 100 {}
lemma RemLit400(a: int) requires a >= 0 ensures cal_rem(a, 400) == a % 400 {}
lemma ShareLit3(i: int) requires i >= 0 ensures crate_share(i, 3) == i / 3 {}
lemma ShareCrates(i: int, c: int) requires i >= 0 && 0 < c <= 4 ensures crate_share(i, c) == i / c {}
