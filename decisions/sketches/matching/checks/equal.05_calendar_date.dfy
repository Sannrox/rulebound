// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Date = C_Date(d_year: int, d_month: int, d_day: int)
/*@Day*/ /*#1*/ ghost predicate V_Day(v_self: T_Date)
{
  f_valid(v_self)
}
/*@rem*/ /*#3*/ /*#2*/ ghost function f_rem(v_a: int, v_b: int): (v_result: int)
  /*#4*/ requires ((v_a >= 0) && (v_b > 0))
  /*#5*/ ensures ((0 <= v_result) && (v_result < v_b))
  /*#6*/ ensures ((v_a < v_b) ==> (v_result == v_a))
{
  var g0 := (v_a < v_b); /*#7*/
  var g1 := (v_a >= v_b); /*#8*/
  assert g0 || g1; /*#9*/
  assert !(g0 && g1); /*#10*/
  if g0 then v_a else
  f_rem((v_a - v_b), v_b)
}
/*@leap*/ /*#11*/  ghost function f_leap(v_y: int): (v_result: bool)
  /*#12*/ requires (v_y >= 1)
{
  var g0 := true; /*#13*/
  assert g0; /*#14*/
  ((f_rem(v_y, 4) == 0) && ((f_rem(v_y, 100) != 0) || (f_rem(v_y, 400) == 0)))
}
/*@days_in*/ /*#15*/  ghost function f_days_in(v_m: int, v_y: int): (v_result: int)
  /*#16*/ requires ((1 <= v_m) && (v_m <= 12))
  /*#17*/ requires (v_y >= 1)
  /*#18*/ ensures ((28 <= v_result) && (v_result <= 31))
  /*#19*/ ensures ((v_m != 2) ==> (v_result >= 30))
{
  var g0 := ((v_m == 2) && f_leap(v_y)); /*#20*/
  var g1 := ((v_m == 2) && (!f_leap(v_y))); /*#21*/
  var g2 := ((((v_m == 4) || (v_m == 6)) || (v_m == 9)) || (v_m == 11)); /*#22*/
  var g3 := (((((((v_m == 1) || (v_m == 3)) || (v_m == 5)) || (v_m == 7)) || (v_m == 8)) || (v_m == 10)) || (v_m == 12)); /*#23*/
  assert g0 || g1 || g2 || g3; /*#24*/
  assert !(g0 && g1); /*#25*/
  assert !(g0 && g2); /*#26*/
  assert !(g1 && g2); /*#27*/
  assert !(g0 && g3); /*#28*/
  assert !(g1 && g3); /*#29*/
  assert !(g2 && g3); /*#30*/
  if g0 then 29 else
  if g1 then 28 else
  if g2 then 30 else
  31
}
/*@valid*/ /*#31*/  ghost function f_valid(v_d: T_Date): (v_result: bool)
{
  var g0 := true; /*#32*/
  assert g0; /*#33*/
  (((((v_d.d_year >= 1) && (1 <= v_d.d_month)) && (v_d.d_month <= 12)) && (1 <= v_d.d_day)) && (v_d.d_day <= f_days_in(v_d.d_month, v_d.d_year)))
}
/*@year_length*/ /*#34*/  ghost function f_year_length(v_y: int): (v_result: int)
  /*#35*/ requires (v_y >= 1)
{
  var g0 := f_leap(v_y); /*#36*/
  var g1 := (!f_leap(v_y)); /*#37*/
  assert g0 || g1; /*#38*/
  assert !(g0 && g1); /*#39*/
  if g0 then 366 else
  365
}
/*@days_before*/ /*#41*/  ghost function f_days_before(v_m: int, v_y: int): (v_result: int)
  /*#42*/ requires ((1 <= v_m) && (v_m <= 12))
  /*#43*/ requires (v_y >= 1)
  /*#44*/ ensures (v_result >= 0)
  /*#40*/ decreases v_m
{
  var g0 := (v_m == 1); /*#45*/
  var g1 := (v_m > 1); /*#46*/
  assert g0 || g1; /*#47*/
  assert !(g0 && g1); /*#48*/
  if g0 then 0 else
  (f_days_in((v_m - 1), v_y) + f_days_before((v_m - 1), v_y))
}
/*@day_of_year*/ /*#49*/  ghost function f_day_of_year(v_d: T_Date): (v_result: int)
  /*#50*/ requires V_Day(v_d)
  /*#51*/ ensures ((1 <= v_result) && (v_result <= f_year_length(v_d.d_year)))
{
  var g0 := true; /*#52*/
  assert g0; /*#53*/
  (f_days_before(v_d.d_month, v_d.d_year) + v_d.d_day)
}
/*@main*/ /*#54*/  ghost function f_main(v_d: T_Date): (v_result: T_Date)
  /*#55*/ requires V_Day(v_d)
  /*#56*/ ensures V_Day(v_result)
  /*#57*/ ensures ((v_result.d_year == v_d.d_year) || (v_result.d_year == (v_d.d_year + 1)))
  /*#58*/ ensures ((v_result.d_year == v_d.d_year) ==> (f_day_of_year(v_result) == (f_day_of_year(v_d) + 1)))
  /*#59*/ ensures ((v_result.d_year != v_d.d_year) ==> ((f_day_of_year(v_result) == 1) && (f_day_of_year(v_d) == f_year_length(v_d.d_year))))
{
  var g0 := (v_d.d_day < f_days_in(v_d.d_month, v_d.d_year)); /*#60*/
  var g1 := ((v_d.d_day == f_days_in(v_d.d_month, v_d.d_year)) && (v_d.d_month < 12)); /*#61*/
  var g2 := ((v_d.d_day == f_days_in(v_d.d_month, v_d.d_year)) && (v_d.d_month == 12)); /*#62*/
  assert g0 || g1 || g2; /*#63*/
  assert !(g0 && g1); /*#64*/
  assert !(g0 && g2); /*#65*/
  assert !(g1 && g2); /*#66*/
  if g0 then v_d.(d_day := (v_d.d_day + 1)) else
  if g1 then C_Date(v_d.d_year, (v_d.d_month + 1), 1) else
  C_Date((v_d.d_year + 1), 1, 1)
}

// ---- reviewer: sketch functions and equality lemmas
/*@main*/ /*#54*/  ghost function n_main(v_d: T_Date): (v_result: T_Date)
  /*#55*/ requires V_Day(v_d)
  /*#56*/ ensures V_Day(v_result)
  /*#57*/ ensures ((v_result.d_year == v_d.d_year) || (v_result.d_year == (v_d.d_year + 1)))
  /*#58*/ ensures ((v_result.d_year == v_d.d_year) ==> (f_day_of_year(v_result) == (f_day_of_year(v_d) + 1)))
  /*#59*/ ensures ((v_result.d_year != v_d.d_year) ==> ((f_day_of_year(v_result) == 1) && (f_day_of_year(v_d) == f_year_length(v_d.d_year))))
{
  var g0 := (v_d.d_day < f_days_in(v_d.d_month, v_d.d_year)); /*#60*/
  var g1 := (v_d.d_day == f_days_in(v_d.d_month, v_d.d_year)); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  if g0 then v_d.(d_day := (v_d.d_day + 1)) else
  (
    var g1_0 := (v_d.d_month < 12); /*#new*/
    var g1_1 := (v_d.d_month == 12); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then C_Date(v_d.d_year, (v_d.d_month + 1), 1) else
    C_Date((v_d.d_year + 1), 1, 1)
  )
}

lemma Same_main(v_d: T_Date)
  requires V_Day(v_d)
  ensures n_main(v_d) == f_main(v_d)
{}
