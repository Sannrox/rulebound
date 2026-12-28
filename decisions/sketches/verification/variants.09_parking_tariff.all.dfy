// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Tariff = C_Tariff(d_grace: int, d_hourly: int, d_cap: int)
/*@Fair*/ /*#1*/ ghost predicate V_Fair(v_self: T_Tariff)
{
  (((((0 <= v_self.d_grace) && (v_self.d_grace < 60)) && (v_self.d_hourly > 0)) && (v_self.d_cap >= v_self.d_hourly)) && (v_self.d_cap <= (24 * v_self.d_hourly)))
}
/*@uncapped*/ /*#2*/  ghost function f_uncapped(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#3*/ requires V_Fair(v_t)
  /*#4*/ requires (v_minutes >= 0)
  /*#5*/ ensures (v_result >= 0)
{
  var g0 := true; /*#6*/
  assert g0; /*#7*/
  (((v_minutes + 59) / 60) * v_t.d_hourly)
}
/*@day_charge*/ /*#8*/  ghost function f_day_charge(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#9*/ requires V_Fair(v_t)
  /*#10*/ requires ((0 <= v_minutes) && (v_minutes <= 1440))
  /*#11*/ ensures ((0 <= v_result) && (v_result <= v_t.d_cap))
  /*#12*/ ensures ((v_result == 0) == (v_minutes == 0))
{
  var g0 := true; /*#13*/
  assert g0; /*#14*/
  (if (f_uncapped(v_t, v_minutes) <= v_t.d_cap) then f_uncapped(v_t, v_minutes) else v_t.d_cap)
}
/*@charge*/ /*#16*/  ghost function f_charge(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#17*/ requires V_Fair(v_t)
  /*#18*/ requires (v_minutes >= 0)
  /*#19*/ ensures (v_result >= 0)
  /*#20*/ ensures ((v_result == 0) == (v_minutes == 0))
  /*#21*/ ensures ((v_minutes <= 1440) ==> (v_result <= v_t.d_cap))
  /*#15*/ decreases v_minutes
{
  var g0 := (v_minutes <= 1440); /*#22*/
  var g1 := (v_minutes > 1440); /*#23*/
  assert g0 || g1; /*#24*/
  assert !(g0 && g1); /*#25*/
  if g0 then f_day_charge(v_t, v_minutes) else
  (v_t.d_cap + f_charge(v_t, (v_minutes - 1440)))
}
/*@main*/ /*#26*/  ghost function f_main(v_t: T_Tariff, v_minutes: int): (v_result: int)
  /*#27*/ requires V_Fair(v_t)
  /*#28*/ requires (v_minutes >= 0)
  /*#29*/ ensures (v_result >= 0)
  /*#30*/ ensures ((v_result == 0) == (v_minutes <= v_t.d_grace))
  /*#31*/ ensures ((v_minutes <= 1440) ==> (v_result <= v_t.d_cap))
  /*#32*/ ensures (v_result <= f_uncapped(v_t, v_minutes))
{
  var g0 := (v_minutes <= v_t.d_grace); /*#33*/
  var g1 := (v_minutes > v_t.d_grace); /*#34*/
  assert g0 || g1; /*#35*/
  assert !(g0 && g1); /*#36*/
  // added: class 2, use of charge_below at the call of charge
  ChargeBelow(v_t, v_minutes);
  if g0 then 0 else
  f_charge(v_t, v_minutes)
}
/*@never_cheaper*/ /*#37*/  ghost function f_never_cheaper(v_t: T_Tariff, v_shorter: int, v_longer: int): (v_result: bool)
  /*#38*/ requires V_Fair(v_t)
  /*#39*/ requires ((0 <= v_shorter) && (v_shorter <= v_longer))
  /*#40*/ ensures v_result
{
  var g0 := true; /*#41*/
  assert g0; /*#42*/
  // added: class 2, use of charge_grows for the two stays
  ChargeGrows(v_t, v_shorter, v_longer);
  (f_main(v_t, v_shorter) <= f_main(v_t, v_longer))
}

// added: class 2, fact charge_below: charge(t, minutes) <= uncapped(t, minutes)
lemma ChargeBelow(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_charge(t, minutes) <= f_uncapped(t, minutes)
  decreases minutes
{
  // added: class 1, rule induction step: the lemma calls itself with the arguments of the recursive call of charge
  if minutes > 1440 {
    ChargeBelow(t, minutes - 1440);
    // added: class 4, one arithmetic step: the product distributes over the 24 hours of a day
    assert ((minutes + 59) / 60 - 24) * t.d_hourly == (minutes + 59) / 60 * t.d_hourly - 24 * t.d_hourly;
  }
}

// added: class 2, fact charge_grows: shorter <= longer implies charge(t, shorter) <= charge(t, longer). The body is empty.
lemma ChargeGrows(t: T_Tariff, shorter: int, longer: int)
  requires V_Fair(t)
  requires 0 <= shorter <= longer
  ensures f_charge(t, shorter) <= f_charge(t, longer)
{
}
