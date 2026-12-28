// Hand translation of the sketch 07_stack_calculator.p6-inline.rule, following the proof translation table of
// decisions/pattern-matching.md. Functions the rewrite does not touch are the tool's own
// output. Lines marked /*#new*/ are obligations the proposed syntax adds or moves.
// Rejected variant for item P6.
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
    f_well_formed(v_tokens[1..], ((v_depth - f_takes(v_tokens[0])) + f_gives(v_tokens[0])))
  )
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
  /*#109*/ ensures (v_result.C_Value? == f_well_formed(v_tokens, |v_stack|))
  /*#110*/ ensures f_located(v_result, v_pos, (v_pos + |v_tokens|))
  /*#107*/ decreases |v_tokens|
{
  var g0 := (|v_tokens| == 0); /*#new*/
  var g1 := (|v_tokens| > 0); /*#new*/
  assert g0 || g1; /*#new*/
  assert !(g0 && g1); /*#new*/
  assert |v_stack| > 0 ==> v_stack == [v_stack[0]] + v_stack[1..]; /*#88*/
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
    var s1_0 := v_tokens[0]; /*#new*/
    var g1_0 := s1_0.C_Push?; /*#new*/
    var g1_1 := s1_0.C_Add?; /*#new*/
    var g1_2 := s1_0.C_Sub?; /*#new*/
    var g1_3 := s1_0.C_Neg?; /*#new*/
    var g1_4 := s1_0.C_Dup?; /*#new*/
    var g1_5 := s1_0.C_Drop?; /*#new*/
    assert g1_0 || g1_1 || g1_2 || g1_3 || g1_4 || g1_5; /*#new*/
    assert !(g1_0 && g1_1); /*#new*/
    assert !(g1_0 && g1_2); /*#new*/
    assert !(g1_1 && g1_2); /*#new*/
    assert !(g1_0 && g1_3); /*#new*/
    assert !(g1_1 && g1_3); /*#new*/
    assert !(g1_2 && g1_3); /*#new*/
    assert !(g1_0 && g1_4); /*#new*/
    assert !(g1_1 && g1_4); /*#new*/
    assert !(g1_2 && g1_4); /*#new*/
    assert !(g1_3 && g1_4); /*#new*/
    assert !(g1_0 && g1_5); /*#new*/
    assert !(g1_1 && g1_5); /*#new*/
    assert !(g1_2 && g1_5); /*#new*/
    assert !(g1_3 && g1_5); /*#new*/
    assert !(g1_4 && g1_5); /*#new*/
    if g1_0 then (var v_n := s1_0.a_Push_0; f_run(v_tokens[1..], ([v_n] + v_stack), (v_pos + 1))) else
    if g1_1 then (
      var g1_1_0 := (|v_stack| < 2); /*#new*/
      var g1_1_1 := (|v_stack| >= 2); /*#new*/
      assert g1_1_0 || g1_1_1; /*#new*/
      assert !(g1_1_0 && g1_1_1); /*#new*/
      if g1_1_0 then C_Underflow(v_pos) else
      f_run(v_tokens[1..], ([(v_stack[1] + v_stack[0])] + v_stack[2..]), (v_pos + 1))
    ) else
    if g1_2 then (
      var g1_2_0 := (|v_stack| < 2); /*#new*/
      var g1_2_1 := (|v_stack| >= 2); /*#new*/
      assert g1_2_0 || g1_2_1; /*#new*/
      assert !(g1_2_0 && g1_2_1); /*#new*/
      if g1_2_0 then C_Underflow(v_pos) else
      f_run(v_tokens[1..], ([(v_stack[1] - v_stack[0])] + v_stack[2..]), (v_pos + 1))
    ) else
    if g1_3 then (
      var g1_3_0 := (|v_stack| < 1); /*#new*/
      var g1_3_1 := (|v_stack| >= 1); /*#new*/
      assert g1_3_0 || g1_3_1; /*#new*/
      assert !(g1_3_0 && g1_3_1); /*#new*/
      if g1_3_0 then C_Underflow(v_pos) else
      f_run(v_tokens[1..], ([(-v_stack[0])] + v_stack[1..]), (v_pos + 1))
    ) else
    if g1_4 then (
      var g1_4_0 := (|v_stack| < 1); /*#new*/
      var g1_4_1 := (|v_stack| >= 1); /*#new*/
      assert g1_4_0 || g1_4_1; /*#new*/
      assert !(g1_4_0 && g1_4_1); /*#new*/
      if g1_4_0 then C_Underflow(v_pos) else
      f_run(v_tokens[1..], ([v_stack[0]] + v_stack), (v_pos + 1))
    ) else
    (
      var g1_5_0 := (|v_stack| < 1); /*#new*/
      var g1_5_1 := (|v_stack| >= 1); /*#new*/
      assert g1_5_0 || g1_5_1; /*#new*/
      assert !(g1_5_0 && g1_5_1); /*#new*/
      if g1_5_0 then C_Underflow(v_pos) else
      f_run(v_tokens[1..], v_stack[1..], (v_pos + 1))
    )
  )
}
/*@main*/ /*#123*/  ghost function f_main(v_tokens: seq<T_Token>): (v_result: T_Outcome)
  /*#124*/ ensures (v_result.C_Value? == f_well_formed(v_tokens, 0))
  /*#125*/ ensures f_located(v_result, 0, |v_tokens|)
{
  var g0 := true; /*#126*/
  assert g0; /*#127*/
  f_run(v_tokens, (var nil4: seq<int> := []; nil4), 0)
}
