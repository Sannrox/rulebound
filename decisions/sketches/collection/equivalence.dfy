// Each removed recursive helper equals the expression that replaces it in the sketches.
// The helper bodies are the ones the tool emits for examples/unfamiliar, with guards folded
// into if-then-else. Every lemma is an induction along the helper's own recursion.
// Run: backend verify equivalence.dfy --verification-time-limit 20 --cores 1

datatype T_Event = C_Request | C_Success | C_Failure
datatype T_Timed = C_Timed(d_ev: T_Event, d_at: int)

// ---- 02_circuit_breaker ----

ghost function in_order(events: seq<T_Timed>): bool
  decreases |events|
{
  if |events| < 2 then true else
  events[0].d_at <= events[1].d_at && in_order(events[1..])
}
lemma in_order_is_all(events: seq<T_Timed>)
  ensures in_order(events) <==>
    forall i: int :: 0 <= i < |events| ==> i == 0 || events[i - 1].d_at <= events[i].d_at
  decreases |events|
{
  if |events| >= 2 {
    in_order_is_all(events[1..]);
    var tail := events[1..];
    if in_order(events) {
      forall i: int | 0 <= i < |events| && i != 0
        ensures events[i - 1].d_at <= events[i].d_at
      {
        if i >= 2 { assert tail[i - 2].d_at <= tail[i - 1].d_at; }
      }
    } else if events[0].d_at <= events[1].d_at {
      var j: int :| 0 <= j < |tail| && j != 0 && !(tail[j - 1].d_at <= tail[j].d_at);
      assert !(events[j].d_at <= events[j + 1].d_at);
    }
  }
}

ghost function no_failure(events: seq<T_Timed>): bool
  decreases |events|
{
  if |events| == 0 then true else
  events[0].d_ev != C_Failure && no_failure(events[1..])
}
lemma no_failure_is_all(events: seq<T_Timed>)
  ensures no_failure(events) <==> forall k: int :: 0 <= k < |events| ==> events[k].d_ev != C_Failure
  decreases |events|
{
  if |events| > 0 {
    no_failure_is_all(events[1..]);
    var tail := events[1..];
    if no_failure(events) {
      forall k: int | 0 <= k < |events| ensures events[k].d_ev != C_Failure {
        if k > 0 { assert tail[k - 1] == events[k]; }
      }
    } else if events[0].d_ev != C_Failure {
      var j: int :| 0 <= j < |tail| && tail[j].d_ev == C_Failure;
      assert events[j + 1].d_ev == C_Failure;
    }
  }
}

// ---- 03_election_tally ----

ghost function valid(ballots: seq<int>, n: int): bool
  decreases |ballots|
{
  if |ballots| == 0 then true else
  0 <= ballots[0] && ballots[0] < n && valid(ballots[1..], n)
}
lemma valid_is_all(ballots: seq<int>, n: int)
  ensures valid(ballots, n) <==> forall k: int :: 0 <= k < |ballots| ==> 0 <= ballots[k] < n
  decreases |ballots|
{
  if |ballots| > 0 {
    valid_is_all(ballots[1..], n);
    var tail := ballots[1..];
    if valid(ballots, n) {
      forall k: int | 0 <= k < |ballots| ensures 0 <= ballots[k] < n {
        if k > 0 { assert tail[k - 1] == ballots[k]; }
      }
    } else if 0 <= ballots[0] < n {
      var j: int :| 0 <= j < |tail| && !(0 <= tail[j] < n);
      assert ballots[j + 1] == tail[j];
    }
  }
}

ghost function count(ballots: seq<int>, c: int): int
  decreases |ballots|
{
  if |ballots| == 0 then 0 else
  if ballots[0] == c then 1 + count(ballots[1..], c) else
  count(ballots[1..], c)
}

ghost function beats_rest(ballots: seq<int>, w: int, k: int): bool
  requires k >= 0
  decreases k
{
  if k == 0 then true else
  (k - 1 == w || count(ballots, k - 1) < count(ballots, w)) && beats_rest(ballots, w, k - 1)
}
// Stated as two implications. As one equivalence the backend does not prove it, although it
// proves each direction. The only trigger of the quantifier is a call of the recursive count.
lemma beats_rest_is_all(ballots: seq<int>, w: int, k: int)
  requires k >= 0
  ensures beats_rest(ballots, w, k) ==>
    (forall c: int :: 0 <= c < k ==> c == w || count(ballots, c) < count(ballots, w))
  ensures (forall c: int :: 0 <= c < k ==> c == w || count(ballots, c) < count(ballots, w)) ==>
    beats_rest(ballots, w, k)
  decreases k
{
  if k > 0 { beats_rest_is_all(ballots, w, k - 1); }
}

ghost function some_winner(ballots: seq<int>, n: int, k: int): bool
  requires 0 <= k <= n
  decreases k
{
  if k == 0 then false else
  beats_rest(ballots, k - 1, n) || some_winner(ballots, n, k - 1)
}
// The replacement calls the one-row beats_rest, which beats_rest_is_all covers.
lemma some_winner_is_any(ballots: seq<int>, n: int, k: int)
  requires 0 <= k <= n
  ensures some_winner(ballots, n, k) ==> (exists c: int :: 0 <= c < k && beats_rest(ballots, c, n))
  ensures (exists c: int :: 0 <= c < k && beats_rest(ballots, c, n)) ==> some_winner(ballots, n, k)
  decreases k
{
  if k > 0 {
    some_winner_is_any(ballots, n, k - 1);
    if beats_rest(ballots, k - 1, n) {
      assert 0 <= k - 1 < k && beats_rest(ballots, k - 1, n);
    }
  }
}

ghost function agrees(ballots: seq<int>, counts: seq<int>, k: int): bool
  requires 0 <= k <= |counts|
  decreases k
{
  if k == 0 then true else
  counts[k - 1] == count(ballots, k - 1) && agrees(ballots, counts, k - 1)
}
lemma agrees_is_all(ballots: seq<int>, counts: seq<int>, k: int)
  requires 0 <= k <= |counts|
  ensures agrees(ballots, counts, k) <==> forall c: int :: 0 <= c < k ==> counts[c] == count(ballots, c)
  decreases k
{
  if k > 0 { agrees_is_all(ballots, counts, k - 1); }
}

ghost function same_prefix(xs: seq<int>, ys: seq<int>, k: int): bool
  requires 0 <= k <= |xs| && k <= |ys|
  decreases k
{
  if k == 0 then true else
  xs[k - 1] == ys[k - 1] && same_prefix(xs, ys, k - 1)
}
lemma same_prefix_is_slice(xs: seq<int>, ys: seq<int>, k: int)
  requires 0 <= k <= |xs| && k <= |ys|
  ensures same_prefix(xs, ys, k) <==> xs[..k] == ys[..k]
  decreases k
{
  if k > 0 {
    same_prefix_is_slice(xs, ys, k - 1);
    assert xs[..k] == xs[..k - 1] + [xs[k - 1]];
    assert ys[..k] == ys[..k - 1] + [ys[k - 1]];
    if xs[..k] == ys[..k] {
      assert xs[..k][k - 1] == ys[..k][k - 1];
      assert xs[..k - 1] == xs[..k][..k - 1] == ys[..k][..k - 1] == ys[..k - 1];
    }
  }
}

ghost function bump(counts: seq<int>, i: int): seq<int>
  requires 0 <= i < |counts|
  decreases |counts|
{
  if i == 0 then [counts[0] + 1] + counts[1..] else
  [counts[0]] + bump(counts[1..], i - 1)
}
lemma bump_is_slices(counts: seq<int>, i: int)
  requires 0 <= i < |counts|
  ensures bump(counts, i) == counts[..i] + [counts[i] + 1] + counts[i + 1..]
  decreases |counts|
{
  if i > 0 {
    var tail := counts[1..];
    bump_is_slices(tail, i - 1);
    assert counts[..i] == [counts[0]] + tail[..i - 1];
    assert counts[i + 1..] == tail[i..];
  }
}

// ---- 04_line_wrap ----

ghost function width(line: seq<int>): int
  decreases |line|
{
  if |line| == 0 then 0 else
  if |line| == 1 then line[0] else
  line[0] + 1 + width(line[1..])
}

ghost function each_fits(words: seq<int>, w: int): bool
  decreases |words|
{
  if |words| == 0 then true else
  words[0] <= w && each_fits(words[1..], w)
}
lemma each_fits_is_all(words: seq<int>, w: int)
  ensures each_fits(words, w) <==> forall k: int :: 0 <= k < |words| ==> words[k] <= w
  decreases |words|
{
  if |words| > 0 {
    each_fits_is_all(words[1..], w);
    var tail := words[1..];
    if each_fits(words, w) {
      forall k: int | 0 <= k < |words| ensures words[k] <= w {
        if k > 0 { assert tail[k - 1] == words[k]; }
      }
    } else if words[0] <= w {
      var j: int :| 0 <= j < |tail| && !(tail[j] <= w);
      assert words[j + 1] == tail[j];
    }
  }
}

ghost function all_fit(lines: seq<seq<int>>, w: int): bool
  decreases |lines|
{
  if |lines| == 0 then true else
  width(lines[0]) <= w && all_fit(lines[1..], w)
}
lemma all_fit_is_all(lines: seq<seq<int>>, w: int)
  ensures all_fit(lines, w) <==> forall k: int :: 0 <= k < |lines| ==> width(lines[k]) <= w
  decreases |lines|
{
  if |lines| > 0 {
    all_fit_is_all(lines[1..], w);
    var tail := lines[1..];
    if all_fit(lines, w) {
      forall k: int | 0 <= k < |lines| ensures width(lines[k]) <= w {
        if k > 0 { assert tail[k - 1] == lines[k]; }
      }
    } else if width(lines[0]) <= w {
      var j: int :| 0 <= j < |tail| && !(width(tail[j]) <= w);
      assert lines[j + 1] == tail[j];
    }
  }
}

ghost function greedy(lines: seq<seq<int>>, w: int): bool
  decreases |lines|
{
  if |lines| < 2 then true else
  |lines[1]| > 0 && width(lines[0]) + 1 + lines[1][0] > w && greedy(lines[1..], w)
}
// Two lemmas, one per direction, each with the known side as a precondition. Stated as one
// equivalence, or as implications in the postcondition, the backend does not prove it. The
// test calls the recursive width, as the test of beats_rest calls the recursive count.
lemma greedy_gives_all(lines: seq<seq<int>>, w: int)
  requires greedy(lines, w)
  ensures forall i: int :: 0 <= i < |lines| ==>
    i == 0 || (|lines[i]| > 0 && width(lines[i - 1]) + 1 + lines[i][0] > w)
  decreases |lines|
{
  if |lines| >= 2 {
    var tail := lines[1..];
    greedy_gives_all(tail, w);
    forall i: int | 0 <= i < |lines|
      ensures i == 0 || (|lines[i]| > 0 && width(lines[i - 1]) + 1 + lines[i][0] > w)
    {
      if i >= 2 {
        assert tail[i - 1] == lines[i] && tail[i - 2] == lines[i - 1];
        assert |tail[i - 1]| > 0 && width(tail[i - 2]) + 1 + tail[i - 1][0] > w;
      }
    }
  }
}
lemma all_gives_greedy(lines: seq<seq<int>>, w: int)
  requires forall i: int :: 0 <= i < |lines| ==>
    i == 0 || (|lines[i]| > 0 && width(lines[i - 1]) + 1 + lines[i][0] > w)
  ensures greedy(lines, w)
  decreases |lines|
{
  if |lines| >= 2 {
    var tail := lines[1..];
    forall i: int | 0 <= i < |tail|
      ensures i == 0 || (|tail[i]| > 0 && width(tail[i - 1]) + 1 + tail[i][0] > w)
    {
      if i > 0 {
        assert lines[i + 1] == tail[i] && lines[i] == tail[i - 1];
        assert |lines[i + 1]| > 0 && width(lines[i]) + 1 + lines[i + 1][0] > w;
      }
    }
    all_gives_greedy(tail, w);
    var first, second := lines[0], lines[1];
    assert |lines[1]| > 0 && width(lines[0]) + 1 + lines[1][0] > w;
  }
}

// ---- 06_access_policy ----

datatype T_Role = C_Viewer | C_Editor | C_Admin
datatype T_Action = C_Read | C_Write | C_Delete
datatype T_Effect = C_Allow | C_Deny
datatype T_Rule = C_Rule(d_role: T_Role, d_action: T_Action, d_effect: T_Effect)
datatype T_Request = C_Request2(d_role: T_Role, d_action: T_Action)

ghost function rank(r: T_Role): int
{
  if r.C_Viewer? then 0 else if r.C_Editor? then 1 else 2
}
ghost function applies(rule: T_Rule, req: T_Request): bool
{
  rank(req.d_role) >= rank(rule.d_role) && rule.d_action == req.d_action
}
ghost function any_match(rules: seq<T_Rule>, req: T_Request, effect: T_Effect): bool
  decreases |rules|
{
  if |rules| == 0 then false else
  (applies(rules[0], req) && rules[0].d_effect == effect) || any_match(rules[1..], req, effect)
}
// Index form, as in the record's table.
lemma any_match_is_any(rules: seq<T_Rule>, req: T_Request, effect: T_Effect)
  ensures any_match(rules, req, effect) <==>
    exists k: int :: 0 <= k < |rules| && applies(rules[k], req) && rules[k].d_effect == effect
  decreases |rules|
{
  if |rules| > 0 {
    any_match_is_any(rules[1..], req, effect);
    var tail := rules[1..];
    if any_match(rules, req, effect) {
      if !(applies(rules[0], req) && rules[0].d_effect == effect) {
        var j: int :| 0 <= j < |tail| && applies(tail[j], req) && tail[j].d_effect == effect;
        assert rules[j + 1] == tail[j];
      }
    } else {
      forall k: int | 0 <= k < |rules|
        ensures !(applies(rules[k], req) && rules[k].d_effect == effect)
      {
        if k > 0 { assert tail[k - 1] == rules[k]; }
      }
    }
  }
}
// Element form, the variant that closes the two open proofs of program 06.
lemma any_match_is_any_element(rules: seq<T_Rule>, req: T_Request, effect: T_Effect)
  ensures any_match(rules, req, effect) <==>
    exists rule: T_Rule :: rule in rules && applies(rule, req) && rule.d_effect == effect
{
  any_match_is_any(rules, req, effect);
  if any_match(rules, req, effect) {
    var k: int :| 0 <= k < |rules| && applies(rules[k], req) && rules[k].d_effect == effect;
    assert rules[k] in rules;
  }
}

// ---- 08_config_merge ----

datatype T_Setting = C_Unset | C_Value(a_Value_0: int)
datatype T_Merge = C_Take(a_Take_0: T_Setting) | C_Conflict(a_Conflict_0: T_Setting, a_Conflict_1: T_Setting)

ghost function merge3(base: T_Setting, ours: T_Setting, theirs: T_Setting): T_Merge
{
  if ours == theirs then C_Take(ours) else
  if ours == base then C_Take(theirs) else
  if theirs == base then C_Take(ours) else
  C_Conflict(ours, theirs)
}
ghost function is_conflict(m: T_Merge): bool { m.C_Conflict? }
ghost function settled(m: T_Merge, base: T_Setting): T_Setting
{
  if m.C_Take? then m.a_Take_0 else base
}

ghost function clashes_exact(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, clashes: seq<int>, i: int): bool
  requires |ours| == |base| && |theirs| == |base|
  requires 0 <= i <= |base|
  decreases |base| - i
{
  if i == |base| then true else
  ((i in clashes) == is_conflict(merge3(base[i], ours[i], theirs[i]))) && clashes_exact(base, ours, theirs, clashes, i + 1)
}
lemma clashes_exact_is_all(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, clashes: seq<int>, i: int)
  requires |ours| == |base| && |theirs| == |base|
  requires 0 <= i <= |base|
  ensures clashes_exact(base, ours, theirs, clashes, i) <==>
    forall k: int :: i <= k < |base| ==> ((k in clashes) == is_conflict(merge3(base[k], ours[k], theirs[k])))
  decreases |base| - i
{
  if i < |base| { clashes_exact_is_all(base, ours, theirs, clashes, i + 1); }
}

ghost function merged_exact(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, merged: seq<T_Setting>, i: int): bool
  requires |ours| == |base| && |theirs| == |base| && |merged| == |base|
  requires 0 <= i <= |base|
  decreases |base| - i
{
  if i == |base| then true else
  merged[i] == settled(merge3(base[i], ours[i], theirs[i]), base[i]) && merged_exact(base, ours, theirs, merged, i + 1)
}
lemma merged_exact_is_all(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, merged: seq<T_Setting>, i: int)
  requires |ours| == |base| && |theirs| == |base| && |merged| == |base|
  requires 0 <= i <= |base|
  ensures merged_exact(base, ours, theirs, merged, i) <==>
    forall k: int :: i <= k < |base| ==> merged[k] == settled(merge3(base[k], ours[k], theirs[k]), base[k])
  decreases |base| - i
{
  if i < |base| { merged_exact_is_all(base, ours, theirs, merged, i + 1); }
}

ghost function within(xs: seq<int>, lo: int, hi: int): bool
  decreases |xs|
{
  if |xs| == 0 then true else
  lo <= xs[0] && xs[0] < hi && within(xs[1..], lo, hi)
}
lemma within_is_all(xs: seq<int>, lo: int, hi: int)
  ensures within(xs, lo, hi) <==> forall k: int :: 0 <= k < |xs| ==> lo <= xs[k] < hi
  decreases |xs|
{
  if |xs| > 0 {
    within_is_all(xs[1..], lo, hi);
    var tail := xs[1..];
    if within(xs, lo, hi) {
      forall k: int | 0 <= k < |xs| ensures lo <= xs[k] < hi {
        if k > 0 { assert tail[k - 1] == xs[k]; }
      }
    } else if lo <= xs[0] < hi {
      var j: int :| 0 <= j < |tail| && !(lo <= tail[j] < hi);
      assert xs[j + 1] == tail[j];
    }
  }
}

// ---- 10_packet_reassembly ----

ghost function unique(xs: seq<int>): bool
  decreases |xs|
{
  if |xs| == 0 then true else
  xs[0] !in xs[1..] && unique(xs[1..])
}
lemma unique_is_all(xs: seq<int>)
  ensures unique(xs) <==> forall i: int :: 0 <= i < |xs| ==> xs[i] !in xs[i + 1..]
  decreases |xs|
{
  if |xs| > 0 {
    unique_is_all(xs[1..]);
    var tail := xs[1..];
    if unique(xs) {
      forall i: int | 0 <= i < |xs| ensures xs[i] !in xs[i + 1..] {
        if i > 0 {
          assert tail[i - 1] == xs[i];
          assert tail[i..] == xs[i + 1..];
        }
      }
    } else if xs[0] !in xs[1..] {
      var j: int :| 0 <= j < |tail| && tail[j] in tail[j + 1..];
      assert tail[j] == xs[j + 1];
      assert tail[j + 1..] == xs[j + 2..];
    }
  }
}

ghost function all_above(xs: seq<int>, bound: int): bool
  decreases |xs|
{
  if |xs| == 0 then true else
  xs[0] > bound && all_above(xs[1..], bound)
}
lemma all_above_is_all(xs: seq<int>, bound: int)
  ensures all_above(xs, bound) <==> forall k: int :: 0 <= k < |xs| ==> xs[k] > bound
  decreases |xs|
{
  if |xs| > 0 {
    all_above_is_all(xs[1..], bound);
    var tail := xs[1..];
    if all_above(xs, bound) {
      forall k: int | 0 <= k < |xs| ensures xs[k] > bound {
        if k > 0 { assert tail[k - 1] == xs[k]; }
      }
    } else if xs[0] > bound {
      var j: int :| 0 <= j < |tail| && !(tail[j] > bound);
      assert xs[j + 1] == tail[j];
    }
  }
}

// The tool finds no measure for this helper. The measure hi - lo is supplied here.
ghost function all_present(xs: seq<int>, lo: int, hi: int): bool
  requires lo <= hi
  decreases hi - lo
{
  if lo == hi then true else
  (hi - 1) in xs && all_present(xs, lo, hi - 1)
}
lemma all_present_is_all(xs: seq<int>, lo: int, hi: int)
  requires lo <= hi
  ensures all_present(xs, lo, hi) <==> forall s: int :: lo <= s < hi ==> s in xs
  decreases hi - lo
{
  if lo < hi { all_present_is_all(xs, lo, hi - 1); }
}

ghost function kept(xs: seq<int>, bound: int, ys: seq<int>): bool
  decreases |xs|
{
  if |xs| == 0 then true else
  (xs[0] < bound || xs[0] in ys) && kept(xs[1..], bound, ys)
}
lemma kept_is_all(xs: seq<int>, bound: int, ys: seq<int>)
  ensures kept(xs, bound, ys) <==> forall k: int :: 0 <= k < |xs| ==> xs[k] < bound || xs[k] in ys
  decreases |xs|
{
  if |xs| > 0 {
    kept_is_all(xs[1..], bound, ys);
    var tail := xs[1..];
    if kept(xs, bound, ys) {
      forall k: int | 0 <= k < |xs| ensures xs[k] < bound || xs[k] in ys {
        if k > 0 { assert tail[k - 1] == xs[k]; }
      }
    } else if xs[0] < bound || xs[0] in ys {
      var j: int :| 0 <= j < |tail| && !(tail[j] < bound || tail[j] in ys);
      assert xs[j + 1] == tail[j];
    }
  }
}

ghost function subset(xs: seq<int>, ys: seq<int>): bool
  decreases |xs|
{
  if |xs| == 0 then true else
  xs[0] in ys && subset(xs[1..], ys)
}
lemma subset_is_all(xs: seq<int>, ys: seq<int>)
  ensures subset(xs, ys) <==> forall k: int :: 0 <= k < |xs| ==> xs[k] in ys
  decreases |xs|
{
  if |xs| > 0 {
    subset_is_all(xs[1..], ys);
    var tail := xs[1..];
    if subset(xs, ys) {
      forall k: int | 0 <= k < |xs| ensures xs[k] in ys {
        if k > 0 { assert tail[k - 1] == xs[k]; }
      }
    } else if xs[0] in ys {
      var j: int :| 0 <= j < |tail| && !(tail[j] in ys);
      assert xs[j + 1] == tail[j];
    }
  }
}
