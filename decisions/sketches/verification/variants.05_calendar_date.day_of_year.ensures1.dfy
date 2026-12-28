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
/*@leap*/ /*#2*/  ghost function f_leap(v_y: int): (v_result: bool)
  /*#3*/ requires (v_y >= 1)
{
  var g0 := true; /*#4*/
  assert g0; /*#5*/
  (((v_y % 4) == 0) && (((v_y % 100) != 0) || ((v_y % 400) == 0)))
}
/*@days_in*/ /*#6*/  ghost function f_days_in(v_m: int, v_y: int): (v_result: int)
  /*#7*/ requires ((1 <= v_m) && (v_m <= 12))
  /*#8*/ requires (v_y >= 1)
  /*#9*/ ensures ((28 <= v_result) && (v_result <= 31))
  /*#10*/ ensures ((v_m != 2) ==> (v_result >= 30))
{
  var g0 := ((v_m == 2) && f_leap(v_y)); /*#11*/
  var g1 := ((v_m == 2) && (!f_leap(v_y))); /*#12*/
  var g2 := ((((v_m == 4) || (v_m == 6)) || (v_m == 9)) || (v_m == 11)); /*#13*/
  var g3 := (((((((v_m == 1) || (v_m == 3)) || (v_m == 5)) || (v_m == 7)) || (v_m == 8)) || (v_m == 10)) || (v_m == 12)); /*#14*/
  assert g0 || g1 || g2 || g3; /*#15*/
  assert !(g0 && g1); /*#16*/
  assert !(g0 && g2); /*#17*/
  assert !(g1 && g2); /*#18*/
  assert !(g0 && g3); /*#19*/
  assert !(g1 && g3); /*#20*/
  assert !(g2 && g3); /*#21*/
  if g0 then 29 else
  if g1 then 28 else
  if g2 then 30 else
  31
}
/*@valid*/ /*#22*/  ghost function f_valid(v_d: T_Date): (v_result: bool)
{
  var g0 := true; /*#23*/
  assert g0; /*#24*/
  (((((v_d.d_year >= 1) && (1 <= v_d.d_month)) && (v_d.d_month <= 12)) && (1 <= v_d.d_day)) && (v_d.d_day <= f_days_in(v_d.d_month, v_d.d_year)))
}
/*@year_length*/ /*#25*/  ghost function f_year_length(v_y: int): (v_result: int)
  /*#26*/ requires (v_y >= 1)
{
  var g0 := f_leap(v_y); /*#27*/
  var g1 := (!f_leap(v_y)); /*#28*/
  assert g0 || g1; /*#29*/
  assert !(g0 && g1); /*#30*/
  if g0 then 366 else
  365
}
/*@days_before*/ /*#32*/  ghost function f_days_before(v_m: int, v_y: int): (v_result: int)
  /*#33*/ requires ((1 <= v_m) && (v_m <= 12))
  /*#34*/ requires (v_y >= 1)
  /*#35*/ ensures (v_result >= 0)
  /*#31*/ decreases v_m
{
  var g0 := (v_m == 1); /*#36*/
  var g1 := (v_m > 1); /*#37*/
  assert g0 || g1; /*#38*/
  assert !(g0 && g1); /*#39*/
  if g0 then 0 else
  (f_days_in((v_m - 1), v_y) + f_days_before((v_m - 1), v_y))
}
/*@day_of_year*/ /*#40*/  ghost function f_day_of_year(v_d: T_Date): (v_result: int)
  /*#41*/ requires V_Day(v_d)
  /*#42*/ ensures ((1 <= v_result) && (v_result <= f_year_length(v_d.d_year)))
{
  var g0 := true; /*#43*/
  assert g0; /*#44*/
  // added: class 2, use of days_grow and days_fill_year for the month of d
  DaysGrow(v_d.d_month, 12, v_d.d_year); DaysFillYear(v_d.d_year);
  (f_days_before(v_d.d_month, v_d.d_year) + v_d.d_day)
}
/*@main*/ /*#45*/  ghost function f_main(v_d: T_Date): (v_result: T_Date)
  /*#46*/ requires V_Day(v_d)
  /*#47*/ ensures V_Day(v_result)
  /*#48*/ ensures ((v_result.d_year == v_d.d_year) || (v_result.d_year == (v_d.d_year + 1)))
  /*#49*/ ensures ((v_result.d_year == v_d.d_year) ==> (f_day_of_year(v_result) == (f_day_of_year(v_d) + 1)))
  /*#50*/ ensures ((v_result.d_year != v_d.d_year) ==> ((f_day_of_year(v_result) == 1) && (f_day_of_year(v_d) == f_year_length(v_d.d_year))))
{
  var g0 := (v_d.d_day < f_days_in(v_d.d_month, v_d.d_year)); /*#51*/
  var g1 := ((v_d.d_day == f_days_in(v_d.d_month, v_d.d_year)) && (v_d.d_month < 12)); /*#52*/
  var g2 := ((v_d.d_day == f_days_in(v_d.d_month, v_d.d_year)) && (v_d.d_month == 12)); /*#53*/
  assert g0 || g1 || g2; /*#54*/
  assert !(g0 && g1); /*#55*/
  assert !(g0 && g2); /*#56*/
  assert !(g1 && g2); /*#57*/
  if g0 then v_d.(d_day := (v_d.d_day + 1)) else
  if g1 then C_Date(v_d.d_year, (v_d.d_month + 1), 1) else
  C_Date((v_d.d_year + 1), 1, 1)
}

// added: class 2, fact days_grow: m <= n implies days_before(m, y) + days_in(m, y) <= days_before(n, y) + days_in(n, y). The body is empty.
lemma DaysGrow(m: int, n: int, y: int)
  requires 1 <= m <= n <= 12
  requires y >= 1
  ensures f_days_before(m, y) + f_days_in(m, y) <= f_days_before(n, y) + f_days_in(n, y)
{
}
// added: class 2, fact days_fill_year: days_before(12, y) + days_in(12, y) == year_length(y). The body is empty.
lemma DaysFillYear(y: int)
  requires y >= 1
  ensures f_days_before(12, y) + f_days_in(12, y) == f_year_length(y)
{
}
