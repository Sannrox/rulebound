// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Config = C_Config(d_threshold: int, d_cooldown: int)
datatype T_Breaker = C_Closed(a_Closed_0: int) | C_Open(a_Open_0: int) | C_HalfOpen
datatype T_Event = C_Request | C_Success | C_Failure
datatype T_Timed = C_Timed(d_ev: T_Event, d_at: int)
/*@Positive*/ /*#1*/ ghost predicate V_Positive(v_self: int)
{
  (v_self > 0)
}
/*@Config*/ /*#2*/ ghost predicate V_Config(v: T_Config)
{
  V_Positive(v.d_threshold) && V_Positive(v.d_cooldown)
}
/*@well_formed*/ /*#3*/  ghost function f_well_formed(v_cfg: T_Config, v_b: T_Breaker): (v_result: bool)
  /*#4*/ requires V_Config(v_cfg)
{
  var s0 := v_b; /*#5*/
  var g0 := s0.C_Closed?; /*#6*/
  var g1 := s0.C_Open?; /*#7*/
  var g2 := s0.C_HalfOpen?; /*#8*/
  assert g0 || g1 || g2; /*#9*/
  assert !(g0 && g1); /*#10*/
  assert !(g0 && g2); /*#11*/
  assert !(g1 && g2); /*#12*/
  if g0 then (var v_n := s0.a_Closed_0; ((0 <= v_n) && (v_n < v_cfg.d_threshold))) else
  if g1 then true else
  true
}
/*@is_open*/ /*#13*/  ghost function f_is_open(v_b: T_Breaker): (v_result: bool)
{
  var s0 := v_b; /*#14*/
  var g0 := s0.C_Closed?; /*#15*/
  var g1 := s0.C_Open?; /*#16*/
  var g2 := s0.C_HalfOpen?; /*#17*/
  assert g0 || g1 || g2; /*#18*/
  assert !(g0 && g1); /*#19*/
  assert !(g0 && g2); /*#20*/
  assert !(g1 && g2); /*#21*/
  if g0 then false else
  if g1 then true else
  false
}
/*@failures*/ /*#22*/  ghost function f_failures(v_b: T_Breaker): (v_result: int)
{
  var s0 := v_b; /*#23*/
  var g0 := s0.C_Closed?; /*#24*/
  var g1 := s0.C_Open?; /*#25*/
  var g2 := s0.C_HalfOpen?; /*#26*/
  assert g0 || g1 || g2; /*#27*/
  assert !(g0 && g1); /*#28*/
  assert !(g0 && g2); /*#29*/
  assert !(g1 && g2); /*#30*/
  if g0 then (var v_n := s0.a_Closed_0; v_n) else
  if g1 then 0 else
  0
}
/*@admits*/ /*#31*/  ghost function f_admits(v_b: T_Breaker, v_now: int): (v_result: bool)
{
  var s0 := v_b; /*#32*/
  var g0 := s0.C_Closed?; /*#33*/
  var g1 := s0.C_Open?; /*#34*/
  var g2 := s0.C_HalfOpen?; /*#35*/
  assert g0 || g1 || g2; /*#36*/
  assert !(g0 && g1); /*#37*/
  assert !(g0 && g2); /*#38*/
  assert !(g1 && g2); /*#39*/
  if g0 then true else
  if g1 then (var v_t := s0.a_Open_0; (v_now >= v_t)) else
  true
}
/*@pick*/ /*#40*/  ghost function f_pick(v_ok: bool, v_yes: T_Breaker, v_no: T_Breaker): (v_result: T_Breaker)
{
  var g0 := v_ok; /*#41*/
  var g1 := (!v_ok); /*#42*/
  assert g0 || g1; /*#43*/
  assert !(g0 && g1); /*#44*/
  if g0 then v_yes else
  v_no
}
/*@step*/ /*#45*/  ghost function f_step(v_cfg: T_Config, v_b: T_Breaker, v_ev: T_Event, v_now: int): (v_result: T_Breaker)
  /*#46*/ requires V_Config(v_cfg)
  /*#47*/ requires f_well_formed(v_cfg, v_b)
  /*#48*/ ensures f_well_formed(v_cfg, v_result)
  /*#49*/ ensures (((!f_is_open(v_b)) && f_is_open(v_result)) ==> ((v_ev == C_Failure) && (v_result == C_Open((v_now + v_cfg.d_cooldown)))))
  /*#50*/ ensures ((f_is_open(v_b) && (!f_is_open(v_result))) ==> (((v_ev == C_Request) && (v_result == C_HalfOpen)) && f_admits(v_b, v_now)))
  /*#51*/ ensures ((f_is_open(v_b) && (v_ev == C_Request)) ==> (f_admits(v_b, v_now) == (v_result == C_HalfOpen)))
  /*#52*/ ensures (((v_ev == C_Success) && (!f_is_open(v_b))) ==> (v_result == C_Closed(0)))
  /*#53*/ ensures (((v_ev == C_Request) && (!f_is_open(v_b))) ==> (v_result == v_b))
  /*#54*/ ensures (f_failures(v_result) <= (f_failures(v_b) + 1))
{
  var s0 := v_b; /*#55*/
  var s1 := v_ev; /*#56*/
  var g0 := s0.C_Closed? && s1.C_Request?; /*#57*/
  var g1 := s0.C_Closed? && s1.C_Success?; /*#58*/
  var g2 := s0.C_Closed? && s1.C_Failure?; /*#59*/
  var g3 := s0.C_Open? && s1.C_Request?; /*#60*/
  var g4 := s0.C_Open? && s1.C_Success?; /*#61*/
  var g5 := s0.C_Open? && s1.C_Failure?; /*#62*/
  var g6 := s0.C_HalfOpen? && s1.C_Request?; /*#63*/
  var g7 := s0.C_HalfOpen? && s1.C_Success?; /*#64*/
  var g8 := s0.C_HalfOpen? && s1.C_Failure?; /*#65*/
  assert g0 || g1 || g2 || g3 || g4 || g5 || g6 || g7 || g8; /*#66*/
  assert !(g0 && g1); /*#67*/
  assert !(g0 && g2); /*#68*/
  assert !(g1 && g2); /*#69*/
  assert !(g0 && g3); /*#70*/
  assert !(g1 && g3); /*#71*/
  assert !(g2 && g3); /*#72*/
  assert !(g0 && g4); /*#73*/
  assert !(g1 && g4); /*#74*/
  assert !(g2 && g4); /*#75*/
  assert !(g3 && g4); /*#76*/
  assert !(g0 && g5); /*#77*/
  assert !(g1 && g5); /*#78*/
  assert !(g2 && g5); /*#79*/
  assert !(g3 && g5); /*#80*/
  assert !(g4 && g5); /*#81*/
  assert !(g0 && g6); /*#82*/
  assert !(g1 && g6); /*#83*/
  assert !(g2 && g6); /*#84*/
  assert !(g3 && g6); /*#85*/
  assert !(g4 && g6); /*#86*/
  assert !(g5 && g6); /*#87*/
  assert !(g0 && g7); /*#88*/
  assert !(g1 && g7); /*#89*/
  assert !(g2 && g7); /*#90*/
  assert !(g3 && g7); /*#91*/
  assert !(g4 && g7); /*#92*/
  assert !(g5 && g7); /*#93*/
  assert !(g6 && g7); /*#94*/
  assert !(g0 && g8); /*#95*/
  assert !(g1 && g8); /*#96*/
  assert !(g2 && g8); /*#97*/
  assert !(g3 && g8); /*#98*/
  assert !(g4 && g8); /*#99*/
  assert !(g5 && g8); /*#100*/
  assert !(g6 && g8); /*#101*/
  assert !(g7 && g8); /*#102*/
  if g0 then v_b else
  if g1 then C_Closed(0) else
  if g2 then (var v_n := s0.a_Closed_0; f_pick(((v_n + 1) < v_cfg.d_threshold), C_Closed((v_n + 1)), C_Open((v_now + v_cfg.d_cooldown)))) else
  if g3 then (var v_t := s0.a_Open_0; f_pick((v_now >= v_t), C_HalfOpen, v_b)) else
  if g4 then v_b else
  if g5 then v_b else
  if g6 then v_b else
  if g7 then C_Closed(0) else
  C_Open((v_now + v_cfg.d_cooldown))
}
/*@in_order*/ /*#104*/  ghost function f_in_order(v_events: seq<T_Timed>): (v_result: bool)
  /*#103*/ decreases |v_events|
{
  var g0 := (|v_events| < 2); /*#105*/
  var g1 := (|v_events| >= 2); /*#106*/
  assert g0 || g1; /*#107*/
  assert !(g0 && g1); /*#108*/
  assert |v_events| > 0 ==> v_events == [v_events[0]] + v_events[1..]; /*#109*/
  if g0 then true else
  ((v_events[0].d_at <= v_events[1].d_at) && f_in_order(v_events[1..]))
}
/*@no_failure*/ /*#111*/  ghost function f_no_failure(v_events: seq<T_Timed>): (v_result: bool)
  /*#110*/ decreases |v_events|
{
  var g0 := (|v_events| == 0); /*#112*/
  var g1 := (|v_events| > 0); /*#113*/
  assert g0 || g1; /*#114*/
  assert !(g0 && g1); /*#115*/
  assert |v_events| > 0 ==> v_events == [v_events[0]] + v_events[1..]; /*#116*/
  if g0 then true else
  ((v_events[0].d_ev != C_Failure) && f_no_failure(v_events[1..]))
}
/*@main*/ /*#118*/  ghost function f_main(v_cfg: T_Config, v_b: T_Breaker, v_events: seq<T_Timed>): (v_result: T_Breaker)
  /*#119*/ requires V_Config(v_cfg)
  /*#120*/ requires f_well_formed(v_cfg, v_b)
  /*#121*/ requires f_in_order(v_events)
  /*#122*/ ensures f_well_formed(v_cfg, v_result)
  /*#123*/ ensures (((!f_is_open(v_b)) && f_no_failure(v_events)) ==> (!f_is_open(v_result)))
  /*#124*/ ensures ((|v_events| == 0) ==> (v_result == v_b))
  /*#117*/ decreases |v_events|
{
  var g0 := (|v_events| == 0); /*#125*/
  var g1 := (|v_events| > 0); /*#126*/
  assert g0 || g1; /*#127*/
  assert !(g0 && g1); /*#128*/
  assert |v_events| > 0 ==> v_events == [v_events[0]] + v_events[1..]; /*#129*/
  if g0 then v_b else
  f_main(v_cfg, f_step(v_cfg, v_b, v_events[0].d_ev, v_events[0].d_at), v_events[1..])
}

// ---- reviewer: sketch functions and equality lemmas
/*@step*/ /*#45*/  ghost function n_step(v_cfg: T_Config, v_b: T_Breaker, v_ev: T_Event, v_now: int): (v_result: T_Breaker)
  /*#46*/ requires V_Config(v_cfg)
  /*#47*/ requires f_well_formed(v_cfg, v_b)
  /*#48*/ ensures f_well_formed(v_cfg, v_result)
  /*#49*/ ensures (((!v_b.C_Open?) && v_result.C_Open?) ==> ((v_ev == C_Failure) && (v_result == C_Open((v_now + v_cfg.d_cooldown)))))
  /*#50*/ ensures ((v_b.C_Open? && (!v_result.C_Open?)) ==> (((v_ev == C_Request) && (v_result == C_HalfOpen)) && f_admits(v_b, v_now)))
  /*#51*/ ensures ((v_b.C_Open? && (v_ev == C_Request)) ==> (f_admits(v_b, v_now) == (v_result == C_HalfOpen)))
  /*#52*/ ensures (((v_ev == C_Success) && (!v_b.C_Open?)) ==> (v_result == C_Closed(0)))
  /*#53*/ ensures (((v_ev == C_Request) && (!v_b.C_Open?)) ==> (v_result == v_b))
  /*#54*/ ensures (f_failures(v_result) <= (f_failures(v_b) + 1))
{
  var s0 := v_b; /*#55*/
  var s1 := v_ev; /*#56*/
  var g0 := s0.C_Closed? && s1.C_Request?; /*#57*/
  var g1 := s0.C_Closed? && s1.C_Success?; /*#58*/
  var g2 := s0.C_Closed? && s1.C_Failure?; /*#59*/
  var g3 := s0.C_Open? && s1.C_Request?; /*#60*/
  var g4 := s0.C_Open? && s1.C_Success?; /*#61*/
  var g5 := s0.C_Open? && s1.C_Failure?; /*#62*/
  var g6 := s0.C_HalfOpen? && s1.C_Request?; /*#63*/
  var g7 := s0.C_HalfOpen? && s1.C_Success?; /*#64*/
  var g8 := s0.C_HalfOpen? && s1.C_Failure?; /*#65*/
  assert g0 || g1 || g2 || g3 || g4 || g5 || g6 || g7 || g8; /*#66*/
  assert !(g0 && g1); /*#67*/
  assert !(g0 && g2); /*#68*/
  assert !(g1 && g2); /*#69*/
  assert !(g0 && g3); /*#70*/
  assert !(g1 && g3); /*#71*/
  assert !(g2 && g3); /*#72*/
  assert !(g0 && g4); /*#73*/
  assert !(g1 && g4); /*#74*/
  assert !(g2 && g4); /*#75*/
  assert !(g3 && g4); /*#76*/
  assert !(g0 && g5); /*#77*/
  assert !(g1 && g5); /*#78*/
  assert !(g2 && g5); /*#79*/
  assert !(g3 && g5); /*#80*/
  assert !(g4 && g5); /*#81*/
  assert !(g0 && g6); /*#82*/
  assert !(g1 && g6); /*#83*/
  assert !(g2 && g6); /*#84*/
  assert !(g3 && g6); /*#85*/
  assert !(g4 && g6); /*#86*/
  assert !(g5 && g6); /*#87*/
  assert !(g0 && g7); /*#88*/
  assert !(g1 && g7); /*#89*/
  assert !(g2 && g7); /*#90*/
  assert !(g3 && g7); /*#91*/
  assert !(g4 && g7); /*#92*/
  assert !(g5 && g7); /*#93*/
  assert !(g6 && g7); /*#94*/
  assert !(g0 && g8); /*#95*/
  assert !(g1 && g8); /*#96*/
  assert !(g2 && g8); /*#97*/
  assert !(g3 && g8); /*#98*/
  assert !(g4 && g8); /*#99*/
  assert !(g5 && g8); /*#100*/
  assert !(g6 && g8); /*#101*/
  assert !(g7 && g8); /*#102*/
  if g0 then v_b else
  if g1 then C_Closed(0) else
  if g2 then (var v_n := s0.a_Closed_0;
    var g2_0 := ((v_n + 1) < v_cfg.d_threshold); /*#new*/
    var g2_1 := ((v_n + 1) >= v_cfg.d_threshold); /*#new*/
    assert g2_0 || g2_1; /*#new*/
    assert !(g2_0 && g2_1); /*#new*/
    if g2_0 then C_Closed((v_n + 1)) else
    C_Open((v_now + v_cfg.d_cooldown))) else
  if g3 then (var v_t := s0.a_Open_0;
    var g3_0 := (v_now >= v_t); /*#new*/
    var g3_1 := (v_now < v_t); /*#new*/
    assert g3_0 || g3_1; /*#new*/
    assert !(g3_0 && g3_1); /*#new*/
    if g3_0 then C_HalfOpen else
    v_b) else
  if g4 then v_b else
  if g5 then v_b else
  if g6 then v_b else
  if g7 then C_Closed(0) else
  C_Open((v_now + v_cfg.d_cooldown))
}

lemma Same_step(v_cfg: T_Config, v_b: T_Breaker, v_ev: T_Event, v_now: int)
  requires V_Config(v_cfg)
  requires f_well_formed(v_cfg, v_b)
  ensures n_step(v_cfg, v_b, v_ev, v_now) == f_step(v_cfg, v_b, v_ev, v_now)
{}

/*@main*/ /*#118*/  ghost function n_main(v_cfg: T_Config, v_b: T_Breaker, v_events: seq<T_Timed>): (v_result: T_Breaker)
  /*#119*/ requires V_Config(v_cfg)
  /*#120*/ requires f_well_formed(v_cfg, v_b)
  /*#121*/ requires f_in_order(v_events)
  /*#122*/ ensures f_well_formed(v_cfg, v_result)
  /*#123*/ ensures (((!v_b.C_Open?) && f_no_failure(v_events)) ==> (!v_result.C_Open?))
  /*#124*/ ensures ((|v_events| == 0) ==> (v_result == v_b))
  /*#117*/ decreases |v_events|
{
  var g0 := (|v_events| == 0); /*#125*/
  var g1 := (|v_events| > 0); /*#126*/
  assert g0 || g1; /*#127*/
  assert !(g0 && g1); /*#128*/
  assert |v_events| > 0 ==> v_events == [v_events[0]] + v_events[1..]; /*#129*/
  if g0 then v_b else
  n_main(v_cfg, n_step(v_cfg, v_b, v_events[0].d_ev, v_events[0].d_at), v_events[1..])
}

lemma Same_main(v_cfg: T_Config, v_b: T_Breaker, v_events: seq<T_Timed>)
  requires V_Config(v_cfg)
  requires f_well_formed(v_cfg, v_b)
  requires f_in_order(v_events)
  ensures n_main(v_cfg, v_b, v_events) == f_main(v_cfg, v_b, v_events)
  decreases |v_events|
{}
