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
  /*probe*/ ensures (v_result <= f_uncapped(v_t, v_minutes))
  /*#44*/ decreases v_minutes
{
  var g0 := (v_minutes <= 1440); /*#51*/
  var g1 := (v_minutes > 1440); /*#52*/
  assert g0 || g1; /*#53*/
  assert !(g0 && g1); /*#54*/
  assert (v_minutes > 1440) ==> (f_uncapped(v_t, v_minutes) == (f_uncapped(v_t, (v_minutes - 1440)) + f_times(24, v_t.d_hourly))); /*probe fact 2*/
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
  (f_main(v_t, v_shorter) <= f_main(v_t, v_longer))
}
