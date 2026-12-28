// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Config = C_Config(d_setpoint: int, d_deadband: int, d_dwell: int)
datatype T_Mode = C_Idle | C_Heating | C_Cooling
datatype T_State = C_State(d_mode: T_Mode, d_since: int)
/*@Positive*/ /*#1*/ ghost predicate V_Positive(v_self: int)
{
  (v_self > 0)
}
/*@Config*/ /*#2*/ ghost predicate V_Config(v: T_Config)
{
  V_Positive(v.d_deadband) && V_Positive(v.d_dwell)
}
/*@too_cold*/ /*#3*/  ghost function f_too_cold(v_cfg: T_Config, v_temp: int): (v_result: bool)
  /*#4*/ requires V_Config(v_cfg)
{
  var g0 := true; /*#5*/
  assert g0; /*#6*/
  (v_temp < (v_cfg.d_setpoint - v_cfg.d_deadband))
}
/*@too_hot*/ /*#7*/  ghost function f_too_hot(v_cfg: T_Config, v_temp: int): (v_result: bool)
  /*#8*/ requires V_Config(v_cfg)
{
  var g0 := true; /*#9*/
  assert g0; /*#10*/
  (v_temp > (v_cfg.d_setpoint + v_cfg.d_deadband))
}
/*@rested*/ /*#11*/  ghost function f_rested(v_cfg: T_Config, v_st: T_State, v_now: int): (v_result: bool)
  /*#12*/ requires V_Config(v_cfg)
{
  var g0 := true; /*#13*/
  assert g0; /*#14*/
  ((v_now - v_st.d_since) >= v_cfg.d_dwell)
}
/*@main*/ /*#15*/  ghost function f_main(v_cfg: T_Config, v_st: T_State, v_temp: int, v_now: int): (v_result: T_State)
  /*#16*/ requires V_Config(v_cfg)
  /*#17*/ requires (v_now >= v_st.d_since)
  /*#18*/ ensures (!((v_st.d_mode == C_Heating) && (v_result.d_mode == C_Cooling)))
  /*#19*/ ensures (!((v_st.d_mode == C_Cooling) && (v_result.d_mode == C_Heating)))
  /*#20*/ ensures ((v_result.d_mode == C_Heating) ==> (v_temp < v_cfg.d_setpoint))
  /*#21*/ ensures ((v_result.d_mode == C_Cooling) ==> (v_temp > v_cfg.d_setpoint))
  /*#22*/ ensures (((v_st.d_mode == C_Idle) && (v_result.d_mode != C_Idle)) ==> ((v_now - v_st.d_since) >= v_cfg.d_dwell))
  /*#23*/ ensures ((v_result.d_mode == v_st.d_mode) ==> (v_result == v_st))
  /*#24*/ ensures ((v_result.d_mode != v_st.d_mode) ==> (v_result.d_since == v_now))
  /*#25*/ ensures ((((v_st.d_mode == C_Idle) && f_rested(v_cfg, v_st, v_now)) && f_too_cold(v_cfg, v_temp)) ==> (v_result.d_mode == C_Heating))
  /*#26*/ ensures ((((v_st.d_mode == C_Idle) && f_rested(v_cfg, v_st, v_now)) && f_too_hot(v_cfg, v_temp)) ==> (v_result.d_mode == C_Cooling))
  /*#27*/ ensures (((v_st.d_mode == C_Heating) && (v_temp >= v_cfg.d_setpoint)) ==> (v_result.d_mode == C_Idle))
  /*#28*/ ensures (((v_st.d_mode == C_Cooling) && (v_temp <= v_cfg.d_setpoint)) ==> (v_result.d_mode == C_Idle))
{
  var s0 := v_st.d_mode; /*#29*/
  var g0 := s0.C_Idle?; /*#30*/
  var g1 := s0.C_Heating?; /*#31*/
  var g2 := s0.C_Cooling?; /*#32*/
  assert g0 || g1 || g2; /*#33*/
  assert !(g0 && g1); /*#34*/
  assert !(g0 && g2); /*#35*/
  assert !(g1 && g2); /*#36*/
  if g0 then f_from_idle(v_cfg, v_st, v_temp, v_now) else
  if g1 then f_keep_or_stop((v_temp < v_cfg.d_setpoint), v_st, v_now) else
  f_keep_or_stop((v_temp > v_cfg.d_setpoint), v_st, v_now)
}
/*@from_idle*/ /*#37*/  ghost function f_from_idle(v_cfg: T_Config, v_st: T_State, v_temp: int, v_now: int): (v_result: T_State)
  /*#38*/ requires V_Config(v_cfg)
  /*#39*/ requires (v_st.d_mode == C_Idle)
  /*#40*/ requires (v_now >= v_st.d_since)
{
  var g0 := (f_rested(v_cfg, v_st, v_now) && f_too_cold(v_cfg, v_temp)); /*#41*/
  var g1 := (f_rested(v_cfg, v_st, v_now) && f_too_hot(v_cfg, v_temp)); /*#42*/
  var g2 := ((!f_rested(v_cfg, v_st, v_now)) || ((!f_too_cold(v_cfg, v_temp)) && (!f_too_hot(v_cfg, v_temp)))); /*#43*/
  assert g0 || g1 || g2; /*#44*/
  assert !(g0 && g1); /*#45*/
  assert !(g0 && g2); /*#46*/
  assert !(g1 && g2); /*#47*/
  if g0 then C_State(C_Heating, v_now) else
  if g1 then C_State(C_Cooling, v_now) else
  v_st
}
/*@keep_or_stop*/ /*#48*/  ghost function f_keep_or_stop(v_needed: bool, v_st: T_State, v_now: int): (v_result: T_State)
  /*#49*/ requires (v_st.d_mode != C_Idle)
  /*#50*/ ensures (v_needed ==> (v_result == v_st))
  /*#51*/ ensures ((!v_needed) ==> (v_result == C_State(C_Idle, v_now)))
{
  var g0 := v_needed; /*#52*/
  var g1 := (!v_needed); /*#53*/
  assert g0 || g1; /*#54*/
  assert !(g0 && g1); /*#55*/
  if g0 then v_st else
  C_State(C_Idle, v_now)
}

// ---- reviewer: sketch functions and equality lemmas
/*@main*/ /*#15*/  ghost function n_main(v_cfg: T_Config, v_st: T_State, v_temp: int, v_now: int): (v_result: T_State)
  /*#16*/ requires V_Config(v_cfg)
  /*#17*/ requires (v_now >= v_st.d_since)
  /*#18*/ ensures (!((v_st.d_mode == C_Heating) && (v_result.d_mode == C_Cooling)))
  /*#19*/ ensures (!((v_st.d_mode == C_Cooling) && (v_result.d_mode == C_Heating)))
  /*#20*/ ensures ((v_result.d_mode == C_Heating) ==> (v_temp < v_cfg.d_setpoint))
  /*#21*/ ensures ((v_result.d_mode == C_Cooling) ==> (v_temp > v_cfg.d_setpoint))
  /*#22*/ ensures (((v_st.d_mode == C_Idle) && (v_result.d_mode != C_Idle)) ==> ((v_now - v_st.d_since) >= v_cfg.d_dwell))
  /*#23*/ ensures ((v_result.d_mode == v_st.d_mode) ==> (v_result == v_st))
  /*#24*/ ensures ((v_result.d_mode != v_st.d_mode) ==> (v_result.d_since == v_now))
  /*#25*/ ensures ((((v_st.d_mode == C_Idle) && f_rested(v_cfg, v_st, v_now)) && f_too_cold(v_cfg, v_temp)) ==> (v_result.d_mode == C_Heating))
  /*#26*/ ensures ((((v_st.d_mode == C_Idle) && f_rested(v_cfg, v_st, v_now)) && f_too_hot(v_cfg, v_temp)) ==> (v_result.d_mode == C_Cooling))
  /*#27*/ ensures (((v_st.d_mode == C_Heating) && (v_temp >= v_cfg.d_setpoint)) ==> (v_result.d_mode == C_Idle))
  /*#28*/ ensures (((v_st.d_mode == C_Cooling) && (v_temp <= v_cfg.d_setpoint)) ==> (v_result.d_mode == C_Idle))
{
  var s0 := v_st.d_mode; /*#29*/
  var g0 := s0.C_Idle?; /*#30*/
  var g1 := s0.C_Heating?; /*#31*/
  var g2 := s0.C_Cooling?; /*#32*/
  assert g0 || g1 || g2; /*#33*/
  assert !(g0 && g1); /*#34*/
  assert !(g0 && g2); /*#35*/
  assert !(g1 && g2); /*#36*/
  if g0 then (
    var g0_0 := (!f_rested(v_cfg, v_st, v_now)); /*#new*/
    var g0_1 := f_rested(v_cfg, v_st, v_now); /*#new*/
    assert g0_0 || g0_1; /*#new*/
    assert !(g0_0 && g0_1); /*#new*/
    if g0_0 then v_st else
    (
      var g0_1_0 := f_too_cold(v_cfg, v_temp); /*#new*/
      var g0_1_1 := f_too_hot(v_cfg, v_temp); /*#new*/
      var g0_1_2 := ((!f_too_cold(v_cfg, v_temp)) && (!f_too_hot(v_cfg, v_temp))); /*#new*/
      assert g0_1_0 || g0_1_1 || g0_1_2; /*#new*/
      assert !(g0_1_0 && g0_1_1); /*#new*/
      assert !(g0_1_0 && g0_1_2); /*#new*/
      assert !(g0_1_1 && g0_1_2); /*#new*/
      if g0_1_0 then C_State(C_Heating, v_now) else
      if g0_1_1 then C_State(C_Cooling, v_now) else
      v_st
    )
  ) else
  if g1 then (
    var g1_0 := (v_temp < v_cfg.d_setpoint); /*#new*/
    var g1_1 := (v_temp >= v_cfg.d_setpoint); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then v_st else
    C_State(C_Idle, v_now)
  ) else
  (
    var g2_0 := (v_temp > v_cfg.d_setpoint); /*#new*/
    var g2_1 := (v_temp <= v_cfg.d_setpoint); /*#new*/
    assert g2_0 || g2_1; /*#new*/
    assert !(g2_0 && g2_1); /*#new*/
    if g2_0 then v_st else
    C_State(C_Idle, v_now)
  )
}

lemma Same_main(v_cfg: T_Config, v_st: T_State, v_temp: int, v_now: int)
  requires V_Config(v_cfg)
  requires (v_now >= v_st.d_since)
  ensures n_main(v_cfg, v_st, v_temp, v_now) == f_main(v_cfg, v_st, v_temp, v_now)
{}
