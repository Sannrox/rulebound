// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Token = C_Push(a_Push_0: int) | C_Add | C_Sub | C_Neg | C_Dup | C_Drop
datatype T_Outcome = C_Value(a_Value_0: int) | C_Underflow(a_Underflow_0: int) | C_Leftover(a_Leftover_0: int)
/*@takes*/ /*#1*/  ghost function f_takes(v_t: T_Token): (v_result: int)
  /*#2*/ ensures ((0 <= v_result) && (v_result <= 2))
{
  var s0 := v_t; /*#3*/
  var g0 := s0.C_Push?; /*#4*/
  var g1 := s0.C_Add?; /*#5*/
  var g2 := s0.C_Sub?; /*#6*/
  var g3 := s0.C_Neg?; /*#7*/
  var g4 := s0.C_Dup?; /*#8*/
  var g5 := s0.C_Drop?; /*#9*/
  assert g0 || g1 || g2 || g3 || g4 || g5; /*#10*/
  assert !(g0 && g1); /*#11*/
  assert !(g0 && g2); /*#12*/
  assert !(g1 && g2); /*#13*/
  assert !(g0 && g3); /*#14*/
  assert !(g1 && g3); /*#15*/
  assert !(g2 && g3); /*#16*/
  assert !(g0 && g4); /*#17*/
  assert !(g1 && g4); /*#18*/
  assert !(g2 && g4); /*#19*/
  assert !(g3 && g4); /*#20*/
  assert !(g0 && g5); /*#21*/
  assert !(g1 && g5); /*#22*/
  assert !(g2 && g5); /*#23*/
  assert !(g3 && g5); /*#24*/
  assert !(g4 && g5); /*#25*/
  if g0 then 0 else
  if g1 then 2 else
  if g2 then 2 else
  if g3 then 1 else
  if g4 then 1 else
  1
}
/*@gives*/ /*#26*/  ghost function f_gives(v_t: T_Token): (v_result: int)
  /*#27*/ ensures ((0 <= v_result) && (v_result <= 2))
{
  var s0 := v_t; /*#28*/
  var g0 := s0.C_Push?; /*#29*/
  var g1 := s0.C_Add?; /*#30*/
  var g2 := s0.C_Sub?; /*#31*/
  var g3 := s0.C_Neg?; /*#32*/
  var g4 := s0.C_Dup?; /*#33*/
  var g5 := s0.C_Drop?; /*#34*/
  assert g0 || g1 || g2 || g3 || g4 || g5; /*#35*/
  assert !(g0 && g1); /*#36*/
  assert !(g0 && g2); /*#37*/
  assert !(g1 && g2); /*#38*/
  assert !(g0 && g3); /*#39*/
  assert !(g1 && g3); /*#40*/
  assert !(g2 && g3); /*#41*/
  assert !(g0 && g4); /*#42*/
  assert !(g1 && g4); /*#43*/
  assert !(g2 && g4); /*#44*/
  assert !(g3 && g4); /*#45*/
  assert !(g0 && g5); /*#46*/
  assert !(g1 && g5); /*#47*/
  assert !(g2 && g5); /*#48*/
  assert !(g3 && g5); /*#49*/
  assert !(g4 && g5); /*#50*/
  if g0 then 1 else
  if g1 then 1 else
  if g2 then 1 else
  if g3 then 1 else
  if g4 then 2 else
  0
}
/*@well_formed*/ /*#52*/  ghost function f_well_formed(v_tokens: seq<T_Token>, v_depth: int): (v_result: bool)
  /*#53*/ requires (v_depth >= 0)
  /*#51*/ decreases |v_tokens|
{
  var g0 := (|v_tokens| == 0); /*#54*/
  var g1 := ((|v_tokens| > 0) && (v_depth < f_takes(v_tokens[0]))); /*#55*/
  var g2 := ((|v_tokens| > 0) && (v_depth >= f_takes(v_tokens[0]))); /*#56*/
  assert g0 || g1 || g2; /*#57*/
  assert !(g0 && g1); /*#58*/
  assert !(g0 && g2); /*#59*/
  assert !(g1 && g2); /*#60*/
  assert |v_tokens| > 0 ==> v_tokens == [v_tokens[0]] + v_tokens[1..]; /*#61*/
  if g0 then (v_depth == 1) else
  if g1 then false else
  f_well_formed(v_tokens[1..], ((v_depth - f_takes(v_tokens[0])) + f_gives(v_tokens[0])))
}
/*@apply*/ /*#62*/  ghost function f_apply(v_t: T_Token, v_stack: seq<int>): (v_result: seq<int>)
  /*#63*/ requires (|v_stack| >= f_takes(v_t))
  /*#64*/ ensures (|v_result| == ((|v_stack| - f_takes(v_t)) + f_gives(v_t)))
{
  var s0 := v_t; /*#65*/
  var g0 := s0.C_Push?; /*#66*/
  var g1 := s0.C_Add?; /*#67*/
  var g2 := s0.C_Sub?; /*#68*/
  var g3 := s0.C_Neg?; /*#69*/
  var g4 := s0.C_Dup?; /*#70*/
  var g5 := s0.C_Drop?; /*#71*/
  assert g0 || g1 || g2 || g3 || g4 || g5; /*#72*/
  assert !(g0 && g1); /*#73*/
  assert !(g0 && g2); /*#74*/
  assert !(g1 && g2); /*#75*/
  assert !(g0 && g3); /*#76*/
  assert !(g1 && g3); /*#77*/
  assert !(g2 && g3); /*#78*/
  assert !(g0 && g4); /*#79*/
  assert !(g1 && g4); /*#80*/
  assert !(g2 && g4); /*#81*/
  assert !(g3 && g4); /*#82*/
  assert !(g0 && g5); /*#83*/
  assert !(g1 && g5); /*#84*/
  assert !(g2 && g5); /*#85*/
  assert !(g3 && g5); /*#86*/
  assert !(g4 && g5); /*#87*/
  assert |v_stack| > 0 ==> v_stack == [v_stack[0]] + v_stack[1..]; /*#88*/
  if g0 then (var v_n := s0.a_Push_0; ([v_n] + v_stack)) else
  if g1 then ([(v_stack[1] + v_stack[0])] + v_stack[2..]) else
  if g2 then ([(v_stack[1] - v_stack[0])] + v_stack[2..]) else
  if g3 then ([(-v_stack[0])] + v_stack[1..]) else
  if g4 then ([v_stack[0]] + v_stack) else
  v_stack[1..]
}
/*@is_value*/ /*#89*/  ghost function f_is_value(v_o: T_Outcome): (v_result: bool)
{
  var s0 := v_o; /*#90*/
  var g0 := s0.C_Value?; /*#91*/
  var g1 := s0.C_Underflow?; /*#92*/
  var g2 := s0.C_Leftover?; /*#93*/
  assert g0 || g1 || g2; /*#94*/
  assert !(g0 && g1); /*#95*/
  assert !(g0 && g2); /*#96*/
  assert !(g1 && g2); /*#97*/
  if g0 then true else
  if g1 then false else
  false
}
/*@located*/ /*#98*/  ghost function f_located(v_o: T_Outcome, v_lo: int, v_hi: int): (v_result: bool)
{
  var s0 := v_o; /*#99*/
  var g0 := s0.C_Value?; /*#100*/
  var g1 := s0.C_Underflow?; /*#101*/
  var g2 := s0.C_Leftover?; /*#102*/
  assert g0 || g1 || g2; /*#103*/
  assert !(g0 && g1); /*#104*/
  assert !(g0 && g2); /*#105*/
  assert !(g1 && g2); /*#106*/
  if g0 then true else
  if g1 then (var v_p := s0.a_Underflow_0; ((v_lo <= v_p) && (v_p < v_hi))) else
  (var v_n := s0.a_Leftover_0; ((v_n != 1) && (v_n >= 0)))
}
/*@run*/ /*#108*/  ghost function f_run(v_tokens: seq<T_Token>, v_stack: seq<int>, v_pos: int): (v_result: T_Outcome)
  /*#109*/ ensures (f_is_value(v_result) == f_well_formed(v_tokens, |v_stack|))
  /*#110*/ ensures f_located(v_result, v_pos, (v_pos + |v_tokens|))
  /*#107*/ decreases |v_tokens|
{
  var g0 := ((|v_tokens| == 0) && (|v_stack| == 1)); /*#111*/
  var g1 := ((|v_tokens| == 0) && (|v_stack| != 1)); /*#112*/
  var g2 := ((|v_tokens| > 0) && (|v_stack| < f_takes(v_tokens[0]))); /*#113*/
  var g3 := ((|v_tokens| > 0) && (|v_stack| >= f_takes(v_tokens[0]))); /*#114*/
  assert g0 || g1 || g2 || g3; /*#115*/
  assert !(g0 && g1); /*#116*/
  assert !(g0 && g2); /*#117*/
  assert !(g1 && g2); /*#118*/
  assert !(g0 && g3); /*#119*/
  assert !(g1 && g3); /*#120*/
  assert !(g2 && g3); /*#121*/
  assert |v_tokens| > 0 ==> v_tokens == [v_tokens[0]] + v_tokens[1..]; /*#122*/
  if g0 then C_Value(v_stack[0]) else
  if g1 then C_Leftover(|v_stack|) else
  if g2 then C_Underflow(v_pos) else
  f_run(v_tokens[1..], f_apply(v_tokens[0], v_stack), (v_pos + 1))
}
/*@main*/ /*#123*/  ghost function f_main(v_tokens: seq<T_Token>): (v_result: T_Outcome)
  /*#124*/ ensures (f_is_value(v_result) == f_well_formed(v_tokens, 0))
  /*#125*/ ensures f_located(v_result, 0, |v_tokens|)
{
  var g0 := true; /*#126*/
  assert g0; /*#127*/
  f_run(v_tokens, (var nil4: seq<int> := []; nil4), 0)
}

// ---- reviewer: sketch functions and equality lemmas
/*@well_formed*/ /*#52*/  ghost function n_well_formed(v_tokens: seq<T_Token>, v_depth: int): (v_result: bool)
  /*#53*/ requires (v_depth >= 0)
  /*#51*/ decreases |v_tokens|
{
  var g0 := (|v_tokens| == 0); /*#54*/
  var g1 := (|v_tokens| > 0); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_tokens| > 0 ==> v_tokens == [v_tokens[0]] + v_tokens[1..]; /*#61*/
  if g0 then (v_depth == 1) else
  (
    var g1_0 := (v_depth < f_takes(v_tokens[0])); /*#new*/
    var g1_1 := (v_depth >= f_takes(v_tokens[0])); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then false else
    n_well_formed(v_tokens[1..], ((v_depth - f_takes(v_tokens[0])) + f_gives(v_tokens[0])))
  )
}

lemma Same_well_formed(v_tokens: seq<T_Token>, v_depth: int)
  requires (v_depth >= 0)
  ensures n_well_formed(v_tokens, v_depth) == f_well_formed(v_tokens, v_depth)
  decreases |v_tokens|
{}

/*@run*/ /*#108*/  ghost function n_run(v_tokens: seq<T_Token>, v_stack: seq<int>, v_pos: int): (v_result: T_Outcome)
  /*#109*/ ensures (v_result.C_Value? == n_well_formed(v_tokens, |v_stack|))
  /*#110*/ ensures f_located(v_result, v_pos, (v_pos + |v_tokens|))
  /*#107*/ decreases |v_tokens|
{
  var g0 := (|v_tokens| == 0); /*#new*/
  var g1 := (|v_tokens| > 0); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_tokens| > 0 ==> v_tokens == [v_tokens[0]] + v_tokens[1..]; /*#122*/
  if g0 then (
    var g0_0 := (|v_stack| == 1); /*#new*/
    var g0_1 := (|v_stack| != 1); /*#new*/
    assert g0_0 || g0_1; /*#new*/
    assert !(g0_0 && g0_1); /*#new*/
    if g0_0 then C_Value(v_stack[0]) else
    C_Leftover(|v_stack|)
  ) else
  (
    var g1_0 := (|v_stack| < f_takes(v_tokens[0])); /*#new*/
    var g1_1 := (|v_stack| >= f_takes(v_tokens[0])); /*#new*/
    assert g1_0 || g1_1; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    if g1_0 then C_Underflow(v_pos) else
    n_run(v_tokens[1..], f_apply(v_tokens[0], v_stack), (v_pos + 1))
  )
}

lemma Same_run(v_tokens: seq<T_Token>, v_stack: seq<int>, v_pos: int)
  ensures n_run(v_tokens, v_stack, v_pos) == f_run(v_tokens, v_stack, v_pos)
  decreases |v_tokens|
{}

/*@main*/ /*#123*/  ghost function n_main(v_tokens: seq<T_Token>): (v_result: T_Outcome)
  /*#124*/ ensures (v_result.C_Value? == n_well_formed(v_tokens, 0))
  /*#125*/ ensures f_located(v_result, 0, |v_tokens|)
{
  var g0 := true; /*#126*/
  assert g0; /*#127*/
  n_run(v_tokens, (var nil4: seq<int> := []; nil4), 0)
}

lemma Same_main(v_tokens: seq<T_Token>)
  ensures n_main(v_tokens) == f_main(v_tokens)
{ Same_run(v_tokens, [], 0); }
