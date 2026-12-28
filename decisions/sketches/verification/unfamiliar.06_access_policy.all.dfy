// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Role = C_Viewer | C_Editor | C_Admin
datatype T_Action = C_Read | C_Write | C_Delete
datatype T_Effect = C_Allow | C_Deny
datatype T_Rule = C_Rule(d_role: T_Role, d_action: T_Action, d_effect: T_Effect)
datatype T_Request = C_Request(d_role: T_Role, d_action: T_Action)
datatype T_Reason = C_ExplicitDeny | C_NoMatchingRule
datatype T_Decision = C_Granted | C_Refused(a_Refused_0: T_Reason)
/*@rank*/ /*#1*/  ghost function f_rank(v_r: T_Role): (v_result: int)
  /*#2*/ ensures ((0 <= v_result) && (v_result <= 2))
{
  var s0 := v_r; /*#3*/
  var g0 := s0.C_Viewer?; /*#4*/
  var g1 := s0.C_Editor?; /*#5*/
  var g2 := s0.C_Admin?; /*#6*/
  assert g0 || g1 || g2; /*#7*/
  assert !(g0 && g1); /*#8*/
  assert !(g0 && g2); /*#9*/
  assert !(g1 && g2); /*#10*/
  if g0 then 0 else
  if g1 then 1 else
  2
}
/*@applies*/ /*#11*/  ghost function f_applies(v_rule: T_Rule, v_req: T_Request): (v_result: bool)
{
  var g0 := true; /*#12*/
  assert g0; /*#13*/
  ((f_rank(v_req.d_role) >= f_rank(v_rule.d_role)) && (v_rule.d_action == v_req.d_action))
}
/*@any_match*/ /*#15*/  ghost function f_any_match(v_rules: seq<T_Rule>, v_req: T_Request, v_effect: T_Effect): (v_result: bool)
  /*#14*/ decreases |v_rules|
{
  var g0 := (|v_rules| == 0); /*#16*/
  var g1 := (|v_rules| > 0); /*#17*/
  assert g0 || g1; /*#18*/
  assert !(g0 && g1); /*#19*/
  assert |v_rules| > 0 ==> v_rules == [v_rules[0]] + v_rules[1..]; /*#20*/
  if g0 then false else
  ((f_applies(v_rules[0], v_req) && (v_rules[0].d_effect == v_effect)) || f_any_match(v_rules[1..], v_req, v_effect))
}
/*@main*/ /*#21*/  ghost function f_main(v_rules: seq<T_Rule>, v_req: T_Request): (v_result: T_Decision)
  /*#22*/ ensures (f_any_match(v_rules, v_req, C_Deny) ==> (v_result == C_Refused(C_ExplicitDeny)))
  /*#23*/ ensures (((!f_any_match(v_rules, v_req, C_Deny)) && f_any_match(v_rules, v_req, C_Allow)) ==> (v_result == C_Granted))
  /*#24*/ ensures (((!f_any_match(v_rules, v_req, C_Deny)) && (!f_any_match(v_rules, v_req, C_Allow))) ==> (v_result == C_Refused(C_NoMatchingRule)))
{
  var g0 := true; /*#25*/
  assert g0; /*#26*/
  f_decide(v_rules, v_req, false)
}
/*@decide*/ /*#28*/  ghost function f_decide(v_rules: seq<T_Rule>, v_req: T_Request, v_allowed: bool): (v_result: T_Decision)
  /*#29*/ ensures (f_any_match(v_rules, v_req, C_Deny) ==> (v_result == C_Refused(C_ExplicitDeny)))
  /*#30*/ ensures (((!f_any_match(v_rules, v_req, C_Deny)) && (v_allowed || f_any_match(v_rules, v_req, C_Allow))) ==> (v_result == C_Granted))
  /*#31*/ ensures (((!f_any_match(v_rules, v_req, C_Deny)) && (!(v_allowed || f_any_match(v_rules, v_req, C_Allow)))) ==> (v_result == C_Refused(C_NoMatchingRule)))
  /*#27*/ decreases |v_rules|
{
  var g0 := ((|v_rules| == 0) && v_allowed); /*#32*/
  var g1 := ((|v_rules| == 0) && (!v_allowed)); /*#33*/
  var g2 := (((|v_rules| > 0) && f_applies(v_rules[0], v_req)) && (v_rules[0].d_effect == C_Deny)); /*#34*/
  var g3 := (((|v_rules| > 0) && f_applies(v_rules[0], v_req)) && (v_rules[0].d_effect == C_Allow)); /*#35*/
  var g4 := ((|v_rules| > 0) && (!f_applies(v_rules[0], v_req))); /*#36*/
  assert g0 || g1 || g2 || g3 || g4; /*#37*/
  assert !(g0 && g1); /*#38*/
  assert !(g0 && g2); /*#39*/
  assert !(g1 && g2); /*#40*/
  assert !(g0 && g3); /*#41*/
  assert !(g1 && g3); /*#42*/
  assert !(g2 && g3); /*#43*/
  assert !(g0 && g4); /*#44*/
  assert !(g1 && g4); /*#45*/
  assert !(g2 && g4); /*#46*/
  assert !(g3 && g4); /*#47*/
  assert |v_rules| > 0 ==> v_rules == [v_rules[0]] + v_rules[1..]; /*#48*/
  if g0 then C_Granted else
  if g1 then C_Refused(C_NoMatchingRule) else
  if g2 then C_Refused(C_ExplicitDeny) else
  if g3 then f_decide(v_rules[1..], v_req, true) else
  f_decide(v_rules[1..], v_req, v_allowed)
}
/*@deny_only_removes*/ /*#49*/  ghost function f_deny_only_removes(v_rules: seq<T_Rule>, v_extra: T_Rule, v_req: T_Request): (v_result: bool)
  /*#50*/ requires (v_extra.d_effect == C_Deny)
  /*#51*/ ensures v_result
{
  var g0 := true; /*#52*/
  assert g0; /*#53*/
  // added: class 1, rule quantified form, used for all arguments
  AnyMatchSomeAll();
  ((f_main((v_rules + [v_extra]), v_req) == C_Granted) ==> (f_main(v_rules, v_req) == C_Granted))
}
/*@order_free*/ /*#54*/  ghost function f_order_free(v_a: seq<T_Rule>, v_b: seq<T_Rule>, v_req: T_Request): (v_result: bool)
  /*#55*/ ensures v_result
{
  var g0 := true; /*#56*/
  assert g0; /*#57*/
  // added: class 1, rule quantified form, used for all arguments
  AnyMatchSomeAll();
  (f_main((v_a + v_b), v_req) == f_main((v_b + v_a), v_req))
}

// added: class 1, rule quantified form (AnyMatchSome), with rule use for all arguments
lemma AnyMatchSome(rules: seq<T_Rule>, req: T_Request, effect: T_Effect)
  ensures f_any_match(rules, req, effect) <==> (exists rule: T_Rule :: rule in rules && f_applies(rule, req) && rule.d_effect == effect)
  decreases |rules|
{
}
lemma AnyMatchSomeAll()
  ensures forall rules: seq<T_Rule>, req: T_Request, effect: T_Effect :: (f_any_match(rules, req, effect) <==> (exists rule: T_Rule :: rule in rules && f_applies(rule, req) && rule.d_effect == effect))
{
  forall rules: seq<T_Rule>, req: T_Request, effect: T_Effect { AnyMatchSome(rules, req, effect); }
}
