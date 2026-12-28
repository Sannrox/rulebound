//@ function f_best(v_req: T_Version, v_have: seq<T_Version>): (v_result: T_Choice)
//@ call f_best: BestStep(v_req, v_have)
//@ function f_picks(v_req: T_Version, v_have: seq<T_Version>, v_c: T_Choice): (v_result: bool)
//@ function f_below(v_a: T_Version, v_b: T_Version): (v_result: bool)
//@ function f_upper(v_req: T_Version): (v_result: T_Version)
//@ function f_allows(v_req: T_Version, v_v: T_Version): (v_result: bool)
//@ function f_none_allowed(v_req: T_Version, v_have: seq<T_Version>): (v_result: bool)
//@ function f_none_newer(v_req: T_Version, v_have: seq<T_Version>, v_v: T_Version): (v_result: bool)

// Proof hints. Every fact below is a checked lemma, nothing is assumed.
// Adapted copy of proofs/best.dfy for the sketch caret_pick.rule, where newer and later are
// nested rows of best. The two target lines for f_newer and f_later are gone, and BestStep
// restates the nested rows of best by hand where it used to call f_newer.

// Every published version is a valid version.
ghost predicate AllValid(have: seq<T_Version>)
{
  forall i :: 0 <= i < |have| ==> V_Version(have[i])
}

// below is a strict order: nothing is below itself and it chains.
lemma BelowStrict(a: T_Version, b: T_Version, c: T_Version)
  requires V_Version(a) && V_Version(b) && V_Version(c)
  ensures !f_below(a, a)
  ensures f_below(a, b) && f_below(b, c) ==> f_below(a, c)
{
}

// Head step: a list with no admitted version has no admitted version newer than any v.
lemma NothingAllowedNothingNewer(req: T_Version, have: seq<T_Version>, v: T_Version)
  requires V_Version(req) && AllValid(have) && V_Version(v)
  requires f_none_allowed(req, have)
  ensures f_none_newer(req, have, v)
  decreases |have|
{
  if |have| > 0 {
    NothingAllowedNothingNewer(req, have[1..], v);
  }
}

// Order step: when nothing admitted is newer than w, nothing admitted is newer than a v above w.
lemma NoneNewerRises(req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version)
  requires V_Version(req) && AllValid(have) && V_Version(w) && V_Version(v)
  requires f_none_newer(req, have, w)
  requires f_below(w, v)
  ensures f_none_newer(req, have, v)
  decreases |have|
{
  if |have| > 0 {
    BelowStrict(w, v, have[0]);
    NoneNewerRises(req, have[1..], w, v);
  }
}

// Each row of best keeps picks. The tail choice c stands for the recursive result,
// so the lemma never mentions best itself.
lemma BestStep(req: T_Version, have: seq<T_Version>)
  requires V_Version(req) && AllValid(have)
  ensures |have| > 0 && !f_allows(req, have[0]) ==>
    forall c :: V_Choice(c) && f_picks(req, have[1..], c) ==> f_picks(req, have, c)
  ensures |have| > 0 && f_allows(req, have[0]) ==>
    forall c :: V_Choice(c) && f_picks(req, have[1..], c) ==>
      f_picks(req, have, if c.C_NoMatch? || f_below(c.a_Chosen_0, have[0]) then C_Chosen(have[0]) else c)
{
  if |have| > 0 {
    var head := have[0];
    var rest := have[1..];
    assert have == [head] + rest;
    forall c | V_Choice(c) && f_picks(req, rest, c)
      ensures !f_allows(req, head) ==> f_picks(req, have, c)
      ensures f_allows(req, head) ==>
        f_picks(req, have, if c.C_NoMatch? || f_below(c.a_Chosen_0, head) then C_Chosen(head) else c)
    {
      BelowStrict(head, head, head);
      if c.C_NoMatch? {
        NothingAllowedNothingNewer(req, rest, head);
      } else {
        var w := c.a_Chosen_0;
        assert w in have;
        if f_below(w, head) {
          NoneNewerRises(req, rest, w, head);
        }
      }
    }
  }
}
