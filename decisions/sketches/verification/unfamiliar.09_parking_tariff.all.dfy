// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Tariff = C_Tariff(d_grace: int, d_hourly: int, d_cap: int)
/*@Fair*/ /*#1*/ ghost predicate V_Fair(v_self: T_Tariff)
{
  (((((0 <= v_self.d_grace) && (v_self.d_grace < 60)) && (v_self.d_hourly > 0)) && (v_self.d_cap >= v_self.d_hourly)) && (v_self.d_cap <= f_times(24, v_self.d_hourly)))
}
/*@times*/ /*#3*/  ghost function f_times(v_n: int, v_k: int): (v_result: int)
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
  (v_k + f_times((v_n - 1), v_k))
}
/*@started_hours*/ /*#13*/  ghost function f_started_hours(v_minutes: int): (v_result: int)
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
  (1 + f_started_hours((v_minutes - 60)))
}
/*@least*/ /*#24*/  ghost function f_least(v_a: int, v_b: int): (v_result: int)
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
/*@uncapped*/ /*#31*/  ghost function f_uncapped(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#32*/ requires V_Fair(v_t)
  /*#33*/ requires (v_minutes >= 0)
  /*#34*/ ensures (v_result >= 0)
{
  var g0 := true; /*#35*/
  assert g0; /*#36*/
  f_times(f_started_hours(v_minutes), v_t.d_hourly)
}
/*@day_charge*/ /*#37*/  ghost function f_day_charge(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#38*/ requires V_Fair(v_t)
  /*#39*/ requires ((0 <= v_minutes) && (v_minutes <= 1440))
  /*#40*/ ensures ((0 <= v_result) && (v_result <= v_t.d_cap))
  /*#41*/ ensures ((v_result == 0) == (v_minutes == 0))
{
  var g0 := true; /*#42*/
  assert g0; /*#43*/
  f_least(f_uncapped(v_t, v_minutes), v_t.d_cap)
}
/*@charge*/ /*#45*/  ghost function f_charge(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#46*/ requires V_Fair(v_t)
  /*#47*/ requires (v_minutes >= 0)
  /*#48*/ ensures (v_result >= 0)
  /*#49*/ ensures ((v_result == 0) == (v_minutes == 0))
  /*#50*/ ensures ((v_minutes <= 1440) ==> (v_result <= v_t.d_cap))
  /*#44*/ decreases v_minutes
{
  var g0 := (v_minutes <= 1440); /*#51*/
  var g1 := (v_minutes > 1440); /*#52*/
  assert g0 || g1; /*#53*/
  assert !(g0 && g1); /*#54*/
  if g0 then f_day_charge(v_t, v_minutes) else
  (v_t.d_cap + f_charge(v_t, (v_minutes - 1440)))
}
/*@main*/ /*#55*/  ghost function f_main(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#56*/ requires V_Fair(v_t)
  /*#57*/ requires (v_minutes >= 0)
  /*#58*/ ensures (v_result >= 0)
  /*#59*/ ensures ((v_result == 0) == (v_minutes <= v_t.d_grace))
  /*#60*/ ensures ((v_minutes <= 1440) ==> (v_result <= v_t.d_cap))
  /*#61*/ ensures (v_result <= f_uncapped(v_t, v_minutes))
{
  var g0 := (v_minutes <= v_t.d_grace); /*#62*/
  var g1 := (v_minutes > v_t.d_grace); /*#63*/
  assert g0 || g1; /*#64*/
  assert !(g0 && g1); /*#65*/
  // added: class 2, use of charge_below at the call of charge
  ChargeBelow(v_t, v_minutes);
  if g0 then 0 else
  f_charge(v_t, v_minutes)
}
/*@never_cheaper*/ /*#66*/  ghost function f_never_cheaper(v_t: T_Tariff, v_shorter: int, v_longer: int): (v_result: bool)
  /*#67*/ requires V_Fair(v_t)
  /*#68*/ requires ((0 <= v_shorter) && (v_shorter <= v_longer))
  /*#69*/ ensures v_result
{
  var g0 := true; /*#70*/
  assert g0; /*#71*/
  // added: class 2, use of charge_grows for the two stays
  ChargeGrows(v_t, v_shorter, v_longer);
  (f_main(v_t, v_shorter) <= f_main(v_t, v_longer))
}

// added: class 2, fact times_is: times(n, k) == n * k. The body is empty.
lemma TimesIs(n: int, k: int)
  requires n >= 0 && k >= 0
  ensures f_times(n, k) == n * k
  decreases n
{
}
// added: class 2, fact hours_are: started_hours(minutes) == (minutes + 59) / 60. The body is empty.
lemma HoursAre(minutes: int)
  requires minutes >= 0
  ensures f_started_hours(minutes) == (minutes + 59) / 60
  decreases minutes
{
}
// added: class 4, both facts at the arguments uncapped and the type Fair pass
lemma UncappedIs(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_uncapped(t, minutes) == (minutes + 59) / 60 * t.d_hourly
  ensures t.d_cap <= 24 * t.d_hourly
{
  HoursAre(minutes); TimesIs(f_started_hours(minutes), t.d_hourly); TimesIs(24, t.d_hourly);
}

// added: class 2, fact charge_below: charge(t, minutes) <= uncapped(t, minutes)
lemma ChargeBelow(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_charge(t, minutes) <= f_uncapped(t, minutes)
  decreases minutes
{
  // added: class 4, the closed forms at both stays
  UncappedIs(t, minutes);
  // added: class 1, rule induction step
  if minutes > 1440 {
    ChargeBelow(t, minutes - 1440);
    UncappedIs(t, minutes - 1440);
    // added: class 4, one arithmetic step: the product distributes over the 24 hours of a day
    assert ((minutes + 59) / 60 - 24) * t.d_hourly == (minutes + 59) / 60 * t.d_hourly - 24 * t.d_hourly;
  }
}

// added: class 2, fact charge_grows: shorter <= longer implies charge(t, shorter) <= charge(t, longer)
lemma ChargeGrows(t: T_Tariff, shorter: int, longer: int)
  requires V_Fair(t)
  requires 0 <= shorter <= longer
  ensures f_charge(t, shorter) <= f_charge(t, longer)
  decreases longer
{
  // added: class 4, the closed forms at both stays
  UncappedIs(t, shorter); UncappedIs(t, longer);
  // added: class 1, rule induction step
  if shorter > 1440 { ChargeGrows(t, shorter - 1440, longer - 1440); }
}
