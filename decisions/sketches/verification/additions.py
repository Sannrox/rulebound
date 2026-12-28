#!/usr/bin/env python3
"""Regenerates the backend files of the V1 survey and checks each one.

Run at the project root: python3 -B decisions/sketches/verification/additions.py
For each open obligation it takes the output of `rulebound emit`, adds the lines listed
below, writes `<program>.<function>.<obligation>.dfy` next to this file and runs the backend
on a copy in a fresh temporary directory. Nothing in the generated functions is changed,
with one exception that is marked: the measure of `all_present` is replaced.
The table it prints is the source of the tables in README.md.
"""
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
TOOL = os.path.join(ROOT, "target", "release", "rulebound")
BACKEND = os.path.join(ROOT, ".tmp", "spikes", "cases", ".local", "backend")


def emit(source):
    return subprocess.run([TOOL, "emit", source], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def backend(text, scratch, name):
    """Runs the backend on a scratch copy. Returns (error blocks, summary line, seconds)."""
    path = os.path.join(scratch, name)
    with open(path, "w") as f:
        f.write(text)
    start = time.time()
    out = subprocess.run(
        [BACKEND, "verify", path, "--verification-time-limit", "20", "--cores", "1"],
        capture_output=True, text=True).stdout
    seconds = time.time() - start
    blocks = [b for b in re.split(r"\n(?=\S+\(\d+,\d+\): (?:Error|Warning))", out) if re.search(r": (Error|Warning)", b)]
    summary = [line for line in out.splitlines() if "verifier finished" in line]
    return blocks, (summary[-1] if summary else out.strip()[-200:]), seconds


# ---- Text of the additions ----

def lemma(comment, text):
    return "// added: %s\n%s" % (comment, text.strip("\n")) + "\n"


def form(name, params, types, req, lhs, rhs, dec, body="", named=False):
    """Rule `quantified form` for one recursive test, with rule `use for all arguments`.

    `named` states the quantified form as a predicate of its own. That is needed when the
    element test calls a recursive function: the backend treats two written copies of such a
    quantifier as different formulas.
    """
    ps = ", ".join("%s: %s" % (p, t) for p, t in zip(params, types))
    args = ", ".join(params)
    r1 = ("  requires %s\n" % req) if req else ""
    g = (" | %s" % req) if req else ""
    g2 = ("%s ==> " % req) if req else ""
    head = ""
    if named:
        head = "ghost predicate %sForm(%s)\n%s{\n  %s\n}\n" % (name, ps, r1, rhs)
        rhs = "%sForm(%s)" % (name, args)
    return lemma(
        "class 1, rule quantified form (%s), with rule use for all arguments" % name,
        """%(head)slemma %(name)s(%(ps)s)
%(r1)s  ensures %(lhs)s <==> %(rhs)s
  decreases %(dec)s
{
%(body)s}
lemma %(name)sAll()
  ensures forall %(ps)s :: %(g2)s(%(lhs)s <==> %(rhs)s)
{
  forall %(ps)s%(g)s { %(name)s(%(args)s); }
}""" % locals())


S = "seq<int>"


def use(*names):
    return "class 1, rule quantified form, used for all arguments", " ".join("%sAll();" % n for n in names)


# ---- The programs ----
# A program lists named additions and, per obligation, which of them it needs.
# An addition is ("tail", text), ("before", anchor, comment, line) or ("replace", old, new, comment).
# An obligation is (additions, probe, class): the probe is a pattern that matches the error
# of the backend for this obligation, so the check can tell that this error is gone.

PROGRAMS = []


def program(prefix, source, additions, obligations, extra=None):
    PROGRAMS.append(dict(prefix=prefix, source=source, additions=additions, obligations=obligations, extra=extra or {}))


# -- Election tally --
ZEROS = lemma(
    "class 2, fact zeros_are_zero: all(i in 0..n, zeros(n)[i] == 0). The body is empty.",
    """
lemma ZerosAll(n: int)
  requires n >= 0
  ensures forall i: int :: 0 <= i < n ==> f_zeros(n)[i] == 0
{
}""")
LEAD = lemma(
    "class 2, fact lead_keeps_top: top(counts, i, best) implies top(counts, len(counts), lead(counts, i, best)),\n"
    "// where top says that best is the first highest tally below i and whether another one equals it. The body is empty.",
    """
ghost predicate Top(counts: seq<int>, i: int, l: T_Lead)
  requires 0 <= i <= |counts|
{
  0 <= l.d_who < i && l.d_votes == counts[l.d_who]
  && (forall j: int :: 0 <= j < i ==> counts[j] <= l.d_votes)
  && (l.d_shared == exists j: int :: 0 <= j < i && j != l.d_who && counts[j] == l.d_votes)
}
lemma LeadTop(counts: seq<int>, i: int, best: T_Lead)
  requires 0 <= i <= |counts|
  requires Top(counts, i, best)
  ensures Top(counts, |counts|, f_lead(counts, i, best))
  decreases |counts| - i
{
}""")
TALLY_ROW = "  if g0 then f_zeros(v_n) else\n"
MAIN_03 = "  f_from_counts(f_tally(v_ballots, v_n))\n"
USE_ZEROS = ("before", TALLY_ROW, "class 2, use of zeros_are_zero at the call of zeros", "ZerosAll(v_n);")
USE_LEAD = ("before", MAIN_03, "class 2, use of lead_keeps_top at the arguments from_counts passes to lead",
            "LeadTop(f_tally(v_ballots, v_n), 1, C_Lead(0, f_tally(v_ballots, v_n)[0], false));")

program("variants.03_election_tally", "examples/variants/03_election_tally.rule", {
    "zeros": [("tail", ZEROS), USE_ZEROS],
    "lead": [("tail", LEAD), USE_LEAD],
}, {
    "tally.ensures2": (["zeros"], r"ensures \(forall v_c: int :: 0 <= v_c < v_n ==> \(v_result\[v_c\]", 2),
    "main.ensures1": (["lead"], r"ensures f_decided\(v_ballots, v_n, v_result\)", 2),
})

Q03 = {
    "ValidAll": form("ValidAll", ["ballots", "n"], [S, "int"], "", "f_valid(ballots, n)",
                     "(forall k: int :: 0 <= k < |ballots| ==> 0 <= ballots[k] < n)", "|ballots|"),
    "BeatsRestAll": form("BeatsRestAll", ["ballots", "w", "k"], [S, "int", "int"], "k >= 0", "f_beats_rest(ballots, w, k)",
                         "(forall c: int :: 0 <= c < k ==> c == w || f_count(ballots, c) < f_count(ballots, w))", "k",
                         "  if k > 0 { BeatsRestAll(ballots, w, k - 1); }\n", named=True),
    "SomeWinnerSome": form("SomeWinnerSome", ["ballots", "n", "k"], [S, "int", "int"], "0 <= k <= n", "f_some_winner(ballots, n, k)",
                           "(exists c: int :: 0 <= c < k && f_beats_rest(ballots, c, n))", "k",
                           "  if k > 0 { SomeWinnerSome(ballots, n, k - 1); }\n", named=True),
    "AgreesAll": form("AgreesAll", ["ballots", "counts", "k"], [S, S, "int"], "0 <= k <= |counts|", "f_agrees(ballots, counts, k)",
                      "(forall c: int :: 0 <= c < k ==> counts[c] == f_count(ballots, c))", "k", named=True),
    "SamePrefixAll": form("SamePrefixAll", ["xs", "ys", "k"], [S, S, "int"], "0 <= k <= |xs| && k <= |ys|", "f_same_prefix(xs, ys, k)",
                          "(forall j: int :: 0 <= j < k ==> xs[j] == ys[j])", "k"),
}
BUMP_ROW = "  if g0 then ([(v_counts[0] + 1)] + v_counts[1..]) else\n"
program("unfamiliar.03_election_tally", "examples/unfamiliar/03_election_tally.rule", {
    "same_prefix": [("tail", Q03["SamePrefixAll"])],
    "valid": [("tail", Q03["ValidAll"])],
    "agrees": [("tail", Q03["AgreesAll"])],
    "beats": [("tail", Q03["BeatsRestAll"])],
    "some": [("tail", Q03["SomeWinnerSome"])],
    "in_bump": [("before", BUMP_ROW) + use("SamePrefixAll")],
    "in_tally": [("before", TALLY_ROW) + use("ValidAll", "AgreesAll", "SamePrefixAll")],
    "in_main": [("before", MAIN_03) + use("ValidAll", "AgreesAll", "BeatsRestAll", "SomeWinnerSome")],
    "zeros": [("tail", ZEROS), USE_ZEROS],
    "lead": [("tail", LEAD), USE_LEAD],
}, {
    "bump.ensures3": (["same_prefix", "in_bump"], r"ensures f_same_prefix\(v_counts, v_result, v_i\)", 1),
    "tally.ensures2": (["valid", "agrees", "same_prefix", "in_tally", "zeros"], r"ensures f_agrees\(v_ballots, v_result, v_n\)", 2),
    "main.ensures1": (["valid", "agrees", "beats", "some", "in_main", "lead"], r"ensures f_decided\(v_ballots, v_n, v_result\)", 2),
})

# -- Calendar date --
DAYS = lemma(
    "class 2, fact days_grow: m <= n implies days_before(m, y) + days_in(m, y) <= days_before(n, y) + days_in(n, y). The body is empty.",
    """
lemma DaysGrow(m: int, n: int, y: int)
  requires 1 <= m <= n <= 12
  requires y >= 1
  ensures f_days_before(m, y) + f_days_in(m, y) <= f_days_before(n, y) + f_days_in(n, y)
{
}""") + lemma(
    "class 2, fact days_fill_year: days_before(12, y) + days_in(12, y) == year_length(y). The body is empty.",
    """
lemma DaysFillYear(y: int)
  requires y >= 1
  ensures f_days_before(12, y) + f_days_in(12, y) == f_year_length(y)
{
}""")
DAY_ROW = "  (f_days_before(v_d.d_month, v_d.d_year) + v_d.d_day)\n"
DAY_PROBE = r"ensures \(\(1 <= v_result\) && \(v_result <= f_year_length"
for prefix, source in [("variants.05_calendar_date", "examples/variants/05_calendar_date.rule"),
                       ("unfamiliar.05_calendar_date", "examples/unfamiliar/05_calendar_date.rule")]:
    program(prefix, source, {
        "facts": [("tail", DAYS), ("before", DAY_ROW, "class 2, use of days_grow and days_fill_year for the month of d",
                                   "DaysGrow(v_d.d_month, 12, v_d.d_year); DaysFillYear(v_d.d_year);")],
        "unfold": [("before", DAY_ROW, "class 2, one stated fact, proved by unfolding days_before twelve times (rule bounded unfolding, fits this obligation only)",
                    "assert {:fuel f_days_before, 12} f_days_before(v_d.d_month, v_d.d_year) + f_days_in(v_d.d_month, v_d.d_year) <= f_year_length(v_d.d_year);")],
    }, {
        "day_of_year.ensures1": (["facts"], DAY_PROBE, 2),
    }, extra={"day_of_year.ensures1.unfold": (["unfold"], DAY_PROBE, 2)} if prefix.startswith("variants") else {})

# -- Access policy --
ANY_MATCH = form("AnyMatchSome", ["rules", "req", "effect"], ["seq<T_Rule>", "T_Request", "T_Effect"], "",
                 "f_any_match(rules, req, effect)",
                 "(exists rule: T_Rule :: rule in rules && f_applies(rule, req) && rule.d_effect == effect)", "|rules|")
program("unfamiliar.06_access_policy", "examples/unfamiliar/06_access_policy.rule", {
    "any_match": [("tail", ANY_MATCH)],
    "in_deny": [("before", "  ((f_main((v_rules + [v_extra]), v_req) == C_Granted) ==> (f_main(v_rules, v_req) == C_Granted))\n") + use("AnyMatchSome")],
    "in_order": [("before", "  (f_main((v_a + v_b), v_req) == f_main((v_b + v_a), v_req))\n") + use("AnyMatchSome")],
}, {
    "deny_only_removes.ensures1": (["any_match", "in_deny"], r"f_main\(\(v_rules \+ \[v_extra\]\)", 1),
    "order_free.ensures1": (["any_match", "in_order"], r"f_main\(\(v_a \+ v_b\)", 1),
})

# -- Config merge --
LEN = "|ours| == |base| && |theirs| == |base|"
ST = "seq<T_Setting>"
SETTLES = lemma(
    "class 2, fact walk_settles: all(k in i..len(base), walk(base, ours, theirs, i).merged[k - i] == settled(merge3(base[k], ours[k], theirs[k]), base[k])).\n"
    "// The lemma carries the measure of walk and its body is empty.",
    """
lemma WalkSettles(base: seq<T_Setting>, ours: seq<T_Setting>, theirs: seq<T_Setting>, i: int)
  requires %s
  requires 0 <= i <= |base|
  ensures forall k: int :: i <= k < |base| ==>
    f_walk(base, ours, theirs, i).d_merged[k - i] == f_settled(f_merge3(base[k], ours[k], theirs[k]), base[k])
  decreases |base| - i
{
}""" % LEN)
MAIN_08 = "  f_report(f_walk(v_base, v_ours, v_theirs, 0))\n"
USE_SETTLES = ("before", MAIN_08, "class 2, use of walk_settles at the call of walk", "WalkSettles(v_base, v_ours, v_theirs, 0);")
program("variants.08_config_merge", "examples/variants/08_config_merge.rule", {
    "settles": [("tail", SETTLES), USE_SETTLES],
}, {
    "main.ensures1": (["settles"], r"ensures f_sound\(v_base, v_ours, v_theirs, v_result\)", 2),
})
WALK_ROW = "  if g0 then C_Acc((var nil10: seq<T_Setting> := []; nil10), (var nil11: seq<int> := []; nil11)) else\n"
program("unfamiliar.08_config_merge", "examples/unfamiliar/08_config_merge.rule", {
    "within": [("tail", form("WithinAll", ["xs", "lo", "hi"], [S, "int", "int"], "", "f_within(xs, lo, hi)",
                             "(forall k: int :: 0 <= k < |xs| ==> lo <= xs[k] < hi)", "|xs|"))],
    "clashes": [("tail", form("ClashesExactAll", ["base", "ours", "theirs", "clashes", "i"], [ST, ST, ST, S, "int"],
                              LEN + " && 0 <= i <= |base|", "f_clashes_exact(base, ours, theirs, clashes, i)",
                              "(forall k: int :: i <= k < |base| ==> ((k in clashes) == f_is_conflict(f_merge3(base[k], ours[k], theirs[k]))))",
                              "|base| - i"))],
    "merged": [("tail", form("MergedExactAll", ["base", "ours", "theirs", "merged", "i"], [ST, ST, ST, ST, "int"],
                             LEN + " && |merged| == |base| && 0 <= i <= |base|", "f_merged_exact(base, ours, theirs, merged, i)",
                             "(forall k: int :: i <= k < |base| ==> merged[k] == f_settled(f_merge3(base[k], ours[k], theirs[k]), base[k]))",
                             "|base| - i"))],
    "walk_within": [("before", WALK_ROW) + use("WithinAll")],
    "walk_clashes": [("before", WALK_ROW) + use("ClashesExactAll")],
    "in_main": [("before", MAIN_08) + use("WithinAll", "ClashesExactAll", "MergedExactAll")],
    "settles": [("tail", SETTLES), USE_SETTLES],
}, {
    "walk.ensures2": (["within", "walk_within"], r"ensures f_within\(v_result.d_clashes, v_i, \|v_base\|\)", 1),
    "walk.ensures4": (["clashes", "walk_clashes"], r"ensures f_clashes_exact\(v_base, v_ours, v_theirs, v_result.d_clashes, v_i\)", 1),
    "main.ensures1": (["within", "clashes", "merged", "in_main", "settles"], r"ensures f_sound\(v_base, v_ours, v_theirs, v_result\)", 2),
})

# -- Parking tariff --
STEP = ("    // added: class 4, one arithmetic step: the product distributes over the 24 hours of a day\n"
        "    assert ((minutes + 59) / 60 - 24) * t.d_hourly == (minutes + 59) / 60 * t.d_hourly - 24 * t.d_hourly;\n")
MAIN_09 = "  if g0 then 0 else\n  f_charge(v_t, v_minutes)\n"
NEVER_09 = "  (f_main(v_t, v_shorter) <= f_main(v_t, v_longer))\n"
USE_BELOW = ("before", MAIN_09, "class 2, use of charge_below at the call of charge", "ChargeBelow(v_t, v_minutes);")
USE_GROWS = ("before", NEVER_09, "class 2, use of charge_grows for the two stays", "ChargeGrows(v_t, v_shorter, v_longer);")
program("variants.09_parking_tariff", "examples/variants/09_parking_tariff.rule", {
    "below": [("tail", lemma(
        "class 2, fact charge_below: charge(t, minutes) <= uncapped(t, minutes)",
        """
lemma ChargeBelow(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_charge(t, minutes) <= f_uncapped(t, minutes)
  decreases minutes
{
  // added: class 1, rule induction step: the lemma calls itself with the arguments of the recursive call of charge
  if minutes > 1440 {
    ChargeBelow(t, minutes - 1440);
%s  }
}""" % STEP)), USE_BELOW],
    "grows": [("tail", lemma(
        "class 2, fact charge_grows: shorter <= longer implies charge(t, shorter) <= charge(t, longer). The body is empty.",
        """
lemma ChargeGrows(t: T_Tariff, shorter: int, longer: int)
  requires V_Fair(t)
  requires 0 <= shorter <= longer
  ensures f_charge(t, shorter) <= f_charge(t, longer)
{
}""")), USE_GROWS],
}, {
    "main.ensures4": (["below"], r"ensures \(v_result <= f_uncapped\(v_t, v_minutes\)\)", 4),
    "never_cheaper.ensures1": (["grows"], r"f_main\(v_t, v_shorter\) <= f_main\(v_t, v_longer\)", 2),
})
CLOSED_09 = lemma(
    "class 2, fact times_is: times(n, k) == n * k. The body is empty.",
    """
lemma TimesIs(n: int, k: int)
  requires n >= 0 && k >= 0
  ensures f_times(n, k) == n * k
  decreases n
{
}""") + lemma(
    "class 2, fact hours_are: started_hours(minutes) == (minutes + 59) / 60. The body is empty.",
    """
lemma HoursAre(minutes: int)
  requires minutes >= 0
  ensures f_started_hours(minutes) == (minutes + 59) / 60
  decreases minutes
{
}""") + lemma(
    "class 4, both facts at the arguments uncapped and the type Fair pass",
    """
lemma UncappedIs(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_uncapped(t, minutes) == (minutes + 59) / 60 * t.d_hourly
  ensures t.d_cap <= 24 * t.d_hourly
{
  HoursAre(minutes); TimesIs(f_started_hours(minutes), t.d_hourly); TimesIs(24, t.d_hourly);
}""")
program("unfamiliar.09_parking_tariff", "examples/unfamiliar/09_parking_tariff.rule", {
    "closed": [("tail", CLOSED_09)],
    "below": [("tail", lemma(
        "class 2, fact charge_below: charge(t, minutes) <= uncapped(t, minutes)",
        """
lemma ChargeBelow(t: T_Tariff, minutes: int)
  requires V_Fair(t)
  requires minutes >= 0
  ensures f_charge(t, minutes) <= f_uncapped(t, minutes)
  decreases minutes
{
  // added: class 4, the closed forms at both stays
  UncappedIs(t, minutes);
  // added: class 1, rule induction step
  if minutes > 1440 {
    ChargeBelow(t, minutes - 1440);
    UncappedIs(t, minutes - 1440);
%s  }
}""" % STEP)), USE_BELOW],
    "grows": [("tail", lemma(
        "class 2, fact charge_grows: shorter <= longer implies charge(t, shorter) <= charge(t, longer)",
        """
lemma ChargeGrows(t: T_Tariff, shorter: int, longer: int)
  requires V_Fair(t)
  requires 0 <= shorter <= longer
  ensures f_charge(t, shorter) <= f_charge(t, longer)
  decreases longer
{
  // added: class 4, the closed forms at both stays
  UncappedIs(t, shorter); UncappedIs(t, longer);
  // added: class 1, rule induction step
  if shorter > 1440 { ChargeGrows(t, shorter - 1440, longer - 1440); }
}""")), USE_GROWS],
}, {
    "main.ensures4": (["closed", "below"], r"ensures \(v_result <= f_uncapped\(v_t, v_minutes\)\)", 4),
    "never_cheaper.ensures1": (["closed", "grows"], r"f_main\(v_t, v_shorter\) <= f_main\(v_t, v_longer\)", 4),
})

# -- Packet reassembly --
DRAIN_OPEN = "{\n  var g0 := (v_next in v_held);"
DRAIN_ROW = "  if g0 then f_drain((v_next + 1), f_remove(v_held, v_next)) else\n"
MEASURE_DRAIN = ("before", DRAIN_OPEN, "class 1, rule length through a call: remove ensures len(result) == len(xs) - 1", "decreases |v_held|")


def remove_keeps(body):
    return lemma(
        "class 2, three facts about remove on a list without repeats. The body is empty.\n"
        "//   remove_keeps_unique: unique(xs) and x in xs implies unique(remove(xs, x))\n"
        "//   remove_takes: unique(xs) and x in xs implies all(y in remove(xs, x), y in xs and y != x)\n"
        "//   remove_leaves: unique(xs) and x in xs implies all(y in xs, y == x or y in remove(xs, x))",
        """
lemma RemoveKeeps(xs: seq<int>, x: int)
  requires f_unique(xs)
  ensures x in xs ==> f_unique(f_remove(xs, x))
  ensures x in xs ==> forall k: int :: 0 <= k < |f_remove(xs, x)| ==> f_remove(xs, x)[k] in xs && f_remove(xs, x)[k] != x
  ensures x in xs ==> forall k: int :: 0 <= k < |xs| ==> xs[k] == x || xs[k] in f_remove(xs, x)
  decreases |xs|
{
%s}""" % body)


USE_REMOVE = [
    ("before", DRAIN_ROW, "class 2, use of the three facts at the call of remove", "RemoveKeeps(v_held, v_next);"),
    ("before", DRAIN_ROW, "class 1, rule membership form: a fact over every element of a list is also given for every member",
     "assert g0 ==> forall y: int :: y in f_remove(v_held, v_next) ==> y in v_held;"),
]
DRAIN_PRE = r"function precondition could not be proved[\s\S]*f_drain\(\(v_next \+ 1\)"
DRAIN_TERM = r"(cannot prove termination|decreases expression)[\s\S]*f_drain\(\(v_next \+ 1\)"
program("variants.10_packet_reassembly", "examples/variants/10_packet_reassembly.rule", {
    "measure": [MEASURE_DRAIN],
    "remove": [("tail", remove_keeps(""))] + USE_REMOVE,
}, {
    "drain.termination": (["measure"], DRAIN_TERM, 1),
    "drain.call_requires": (["remove"], DRAIN_PRE, 2),
})
Q10 = {
    "unique": form("UniqueAll", ["xs"], [S], "", "f_unique(xs)", "(forall i: int :: 0 <= i < |xs| ==> xs[i] !in xs[(i + 1)..])", "|xs|"),
    "above": form("AllAboveAll", ["xs", "bound"], [S, "int"], "", "f_all_above(xs, bound)", "(forall k: int :: 0 <= k < |xs| ==> xs[k] > bound)", "|xs|"),
    "present": form("AllPresentAll", ["xs", "lo", "hi"], [S, "int", "int"], "lo <= hi", "f_all_present(xs, lo, hi)",
                    "(forall s: int :: lo <= s < hi ==> s in xs)", "hi - lo"),
    "kept": form("KeptAll", ["xs", "bound", "ys"], [S, "int", S], "", "f_kept(xs, bound, ys)",
                 "(forall k: int :: 0 <= k < |xs| ==> xs[k] < bound || xs[k] in ys)", "|xs|"),
    "subset": form("SubsetAll", ["xs", "ys"], [S, S], "", "f_subset(xs, ys)", "(forall k: int :: 0 <= k < |xs| ==> xs[k] in ys)", "|xs|"),
}
MAIN_10 = "  if g0 then v_w else\n  f_drain(v_w.d_next, (v_w.d_held + [v_seq]))\n"
additions_10 = {name: [("tail", text)] for name, text in Q10.items()}
additions_10.update({
    "measure_present": [("replace", "  /*#19*/ decreases v_hi\n", "  /*#19*/ decreases v_hi - v_lo\n",
                         "class 1, rule countdown to a bound: requires lo <= hi. This line replaces the proposed measure v_hi.")],
    "measure": [MEASURE_DRAIN],
    "remove": [("tail", remove_keeps("  // added: class 1, rule quantified form, used for all arguments\n  UniqueAllAll();\n"))] + USE_REMOVE,
    "drain_forms": [("before", DRAIN_ROW) + use("UniqueAll", "AllAboveAll", "AllPresentAll", "KeptAll", "SubsetAll")],
    "main_pre": [("before", MAIN_10) + use("UniqueAll", "AllAboveAll")],
    "main_4": [("before", MAIN_10) + use("AllAboveAll")],
    "main_5": [("before", MAIN_10) + use("KeptAll")],
    "main_6": [("before", MAIN_10) + use("SubsetAll")],
})
program("unfamiliar.10_packet_reassembly", "examples/unfamiliar/10_packet_reassembly.rule", additions_10, {
    "all_present.termination": (["measure_present"], r"decreases expression must be bounded below by 0[\s\S]*f_all_present", 1),
    "drain.termination": (["measure"], DRAIN_TERM, 1),
    "drain.call_requires": (["unique", "above", "present", "kept", "subset", "drain_forms", "remove"], DRAIN_PRE, 2),
    "main.call_requires": (["unique", "above", "main_pre"], r"function precondition could not be proved[\s\S]*f_drain\(v_w.d_next", 1),
    "main.ensures4": (["above", "main_4"], r"ensures \(v_result.d_next !in \(v_w.d_held \+ \[v_seq\]\)\)", 1),
    "main.ensures5": (["kept", "main_5"], r"ensures f_kept\(\(v_w.d_held \+ \[v_seq\]\), v_result.d_next, v_result.d_held\)", 1),
    "main.ensures6": (["subset", "main_6"], r"ensures f_subset\(v_result.d_held, \(v_w.d_held \+ \[v_seq\]\)\)", 1),
})

# -- Caret pick --
VALID_HAVE = "V_Version(req) && (forall i: int :: 0 <= i < |have| ==> V_Version(have[i]))"
VT, VS = "T_Version", "seq<T_Version>"
Q_CARET = form("NoneAllowedAll", ["req", "have"], [VT, VS], VALID_HAVE, "f_none_allowed(req, have)",
               "(forall k: int :: 0 <= k < |have| ==> !f_allows(req, have[k]))", "|have|") + \
    form("NoneNewerAll", ["req", "have", "v"], [VT, VS, VT], VALID_HAVE + " && V_Version(v)", "f_none_newer(req, have, v)",
         "(forall k: int :: 0 <= k < |have| ==> !(f_allows(req, have[k]) && f_below(v, have[k])))", "|have|")
FACTS_CARET = lemma(
    "class 2, fact allowed_newer: none_allowed(req, have) implies none_newer(req, have, v). The body is empty.",
    """
lemma AllowedNewer(req: T_Version, have: seq<T_Version>, v: T_Version)
  requires %(V)s && V_Version(v)
  ensures f_none_allowed(req, have) ==> f_none_newer(req, have, v)
  decreases |have|
{
}""" % {"V": VALID_HAVE}) + lemma(
    "class 2, fact newer_rises: (none_newer(req, have, w) and below(w, v)) implies none_newer(req, have, v). The body is empty.",
    """
lemma NewerRises(req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version)
  requires %(V)s && V_Version(w) && V_Version(v)
  ensures f_none_newer(req, have, w) && f_below(w, v) ==> f_none_newer(req, have, v)
  decreases |have|
{
}""" % {"V": VALID_HAVE}) + lemma(
    "class 1, rule use for all arguments, for both facts",
    """
lemma AllowedNewerAll()
  ensures forall req: T_Version, have: seq<T_Version>, v: T_Version :: %(V)s && V_Version(v) ==>
    (f_none_allowed(req, have) ==> f_none_newer(req, have, v))
{
  forall req: T_Version, have: seq<T_Version>, v: T_Version | %(V)s && V_Version(v) { AllowedNewer(req, have, v); }
}
lemma NewerRisesAll()
  ensures forall req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version :: %(V)s && V_Version(w) && V_Version(v) ==>
    (f_none_newer(req, have, w) && f_below(w, v) ==> f_none_newer(req, have, v))
{
  forall req: T_Version, have: seq<T_Version>, w: T_Version, v: T_Version | %(V)s && V_Version(w) && V_Version(v) { NewerRises(req, have, w, v); }
}""" % {"V": VALID_HAVE})
BEST_ROW = "  if g0 then (var c4 := C_NoMatch; assert V_Choice(c4); /*#29*/ c4) else\n"
BEST_PROBE = r"ensures f_picks\(v_req, v_have, v_result\)"
program("variants.caret_pick", "examples/variants/caret_pick.rule", {
    "forms": [("tail", Q_CARET), ("before", BEST_ROW) + use("NoneAllowedAll", "NoneNewerAll")],
    "facts": [("tail", FACTS_CARET), ("before", BEST_ROW, "class 2, use of allowed_newer and newer_rises, for all arguments", "AllowedNewerAll(); NewerRisesAll();")],
}, {
    "best.ensures1": (["forms"], BEST_PROBE, 1),
}, extra={"best.ensures1.facts": (["facts"], BEST_PROBE, 2)})

# -- Bracket scan --
BRACKET = """
// added: class 4, the tokens the scanner still has open, outermost first
ghost function Opens(stack: seq<int>): (r: seq<T_Tok>)
  ensures |r| == |stack|
  ensures forall j: int :: 0 <= j < |r| ==> r[j].C_Open?
  ensures |stack| > 0 ==> r[|r| - 1] == C_Open(stack[0])
  decreases |stack|
{
  if |stack| == 0 then [] else Opens(stack[1..]) + [C_Open(stack[0])]
}
// added: class 4, a list of opening tokens has no pair to cancel
lemma CancelOpens(xs: seq<T_Tok>)
  requires forall j: int :: 0 <= j < |xs| ==> xs[j].C_Open?
  ensures f_cancel(xs) == xs
  decreases |xs|
{
  if |xs| >= 2 { CancelOpens(xs[1..]); }
}
// added: class 4, the first pair after a run of opening tokens is the one that cancels
lemma CancelFirstPair(q: seq<T_Tok>, k: int, r: seq<T_Tok>)
  requires forall j: int :: 0 <= j < |q| ==> q[j].C_Open?
  ensures f_cancel(q + [C_Open(k), C_Close(k)] + r) == q + r
  decreases |q|
{
  var xs := q + [C_Open(k), C_Close(k)] + r;
  if |q| == 0 {
    assert xs[2..] == r;
  } else {
    assert xs[1..] == q[1..] + [C_Open(k), C_Close(k)] + r;
    CancelFirstPair(q[1..], k, r);
    assert [xs[0]] + (q[1..] + r) == q + r;
  }
}
// added: class 4, a closing token at n that its left neighbour does not match, after opening tokens only
ghost predicate Stuck(xs: seq<T_Tok>, n: int)
{
  0 <= n < |xs| && xs[n].C_Close?
  && (forall j: int :: 0 <= j < n ==> xs[j].C_Open?)
  && (n > 0 ==> xs[n - 1].a_Open_0 != xs[n].a_Close_0)
}
// added: class 4, cancelling keeps a stuck prefix
lemma CancelKeepsStuck(xs: seq<T_Tok>, n: int)
  requires Stuck(xs, n)
  ensures |f_cancel(xs)| > n && f_cancel(xs)[..n + 1] == xs[..n + 1]
  ensures Stuck(f_cancel(xs), n)
  decreases n
{
  if |xs| >= 2 {
    assert !f_pair(xs[0], xs[1]);
    if n > 0 {
      CancelKeepsStuck(xs[1..], n - 1);
      assert f_cancel(xs) == [xs[0]] + f_cancel(xs[1..]);
      assert f_cancel(xs)[..n + 1] == [xs[0]] + f_cancel(xs[1..])[..n];
      assert xs[..n + 1] == [xs[0]] + xs[1..][..n];
    }
  }
}
// added: class 4, a stuck list never reduces to nothing
lemma StuckNeverReduces(xs: seq<T_Tok>, n: int, fuel: int)
  requires Stuck(xs, n)
  requires fuel >= 0
  ensures !f_reduces(xs, fuel)
  decreases fuel
{
  if fuel > 0 && f_cancel(xs) != xs {
    CancelKeepsStuck(xs, n);
    StuckNeverReduces(f_cancel(xs), n, fuel - 1);
  }
}
// added: class 4, the scanner agrees with the oracle on what is still open followed by the rest of the input
lemma ScanReduces(ts: seq<T_Tok>, i: int, stack: seq<int>, fuel: int)
  requires 0 <= i <= |ts|
  requires fuel >= |stack| + |f_strip(ts[i..])|
  ensures (f_scan(ts, i, stack) == C_Balanced) == f_reduces(Opens(stack) + f_strip(ts[i..]), fuel)
  decreases |ts| - i
{
  var p := Opens(stack);
  var x := p + f_strip(ts[i..]);
  if i == |ts| {
    assert x == p;
    CancelOpens(p);
  } else {
    assert ts[i..][1..] == ts[i + 1..];
    var rest := f_strip(ts[i + 1..]);
    var t := ts[i];
    if t.C_Text? {
      ScanReduces(ts, i + 1, stack, fuel);
    } else if t.C_Open? {
      assert ([t.a_Open_0] + stack)[1..] == stack;
      assert x == Opens([t.a_Open_0] + stack) + rest;
      ScanReduces(ts, i + 1, [t.a_Open_0] + stack, fuel);
    } else {
      var k := t.a_Close_0;
      assert x == p + [C_Close(k)] + rest;
      if |stack| > 0 && stack[0] == k {
        var q := Opens(stack[1..]);
        assert x == q + [C_Open(k), C_Close(k)] + rest;
        CancelFirstPair(q, k, rest);
        ScanReduces(ts, i + 1, stack[1..], fuel - 1);
      } else {
        assert Stuck(x, |p|);
        StuckNeverReduces(x, |p|, fuel);
      }
    }
  }
}
"""
SCAN_ROW = "  f_scan(v_ts, 0, (var nil2: seq<int> := []; nil2))\n"
for prefix, source in [("variants.bracket_scan", "examples/variants/bracket_scan.rule"), ("stress.bracket_scan", "examples/stress/bracket_scan.rule")]:
    program(prefix, source, {
        "proof": [("tail", BRACKET.strip("\n") + "\n"),
                  ("before", SCAN_ROW, "class 4, use of the lemma at the start of the scan, with the fuel the oracle gets",
                   "assert v_ts[0..] == v_ts;\n  assert Opens([]) + f_strip(v_ts) == f_strip(v_ts);\n  ScanReduces(v_ts, 0, [], |v_ts|);")],
    }, {
        "main.ensures3": (["proof"], r"ensures \(\(v_result == C_Balanced\) == f_nested\(v_ts\)\)", 4),
    })

# -- Parcel check digit --
PARCEL_ROW = "  if g0 then (var c4 := C_TooShort; assert V_Label(c4); /*#12*/ c4) else\n"
PARCEL_PROBE = r"f_last\(v_code\) == f_check\(f_init\(v_code\)\)"


def full_splits(before):
    return lemma(
        "class 2, fact full_splits: len(ds) > 0 implies full(ds) == weighted(init(ds)) + last(ds).\n"
        "// The backend's own induction guess is switched off: with it the lemma times out.",
        """
lemma {:induction false} FullSplits(ds: seq<int>)
  requires forall i: int :: 0 <= i < |ds| ==> V_Digit(ds[i])
  requires |ds| > 0
  ensures f_full(ds) == f_weighted(f_init(ds)) + f_last(ds)
  decreases |ds|
{
%s  // added: class 1, rule induction step: the lemma calls itself on the tail, as full does
  if |ds| > 1 { FullSplits(ds[1..]); }
}""" % before)


program("variants.parcel_check_digit", "examples/variants/parcel_check_digit.rule", {
    "splits": [("tail", full_splits("")),
               ("before", PARCEL_ROW, "class 2, use of full_splits at the call of full",
                "assert |v_code| > 0 ==> (FullSplits(v_code); f_full(v_code) == f_weighted(f_init(v_code)) + f_last(v_code));")],
}, {
    "main.ensures2": (["splits"], PARCEL_PROBE, 2),
})
CLOSED_PARCEL = lemma(
    "class 2, fact mod10_is: mod10(n) == n % 10. The body is empty.",
    """
lemma Mod10Is(n: int)
  requires n >= 0
  ensures f_mod10(n) == n % 10
  decreases n
{
}""") + lemma(
    "class 2, fact odd_is: odd(n) == (n % 2 == 1). The body is empty. The second lemma is rule use for all arguments.",
    """
lemma OddIs(n: int)
  requires n >= 0
  ensures f_odd(n) == (n % 2 == 1)
  decreases n
{
}
lemma OddIsAll()
  ensures forall n: int :: n >= 0 ==> f_odd(n) == (n % 2 == 1)
{
  forall n: int | n >= 0 { OddIs(n); }
}""")
program("stress.parcel_check_digit", "examples/stress/parcel_check_digit.rule", {
    "splits": [("tail", CLOSED_PARCEL + full_splits("  // added: class 2, use of odd_is, for all arguments\n  OddIsAll();\n")),
               ("before", PARCEL_ROW, "class 2, use of full_splits and of mod10_is at the two sums main compares",
                "assert |v_code| > 0 ==> (FullSplits(v_code); Mod10Is(f_full(v_code)); Mod10Is(f_weighted(f_init(v_code)));\n"
                "    f_full(v_code) == f_weighted(f_init(v_code)) + f_last(v_code) && f_mod10(f_full(v_code)) == f_full(v_code) % 10\n"
                "    && f_mod10(f_weighted(f_init(v_code))) == f_weighted(f_init(v_code)) % 10);")],
}, {
    "main.ensures2": (["splits"], PARCEL_PROBE, 2),
})


# ---- The same rule on programs that already prove ----
# Each entry: file name, source, the hint line of the companion to drop (or None), the function
# bodies that get the calls, and the quantified forms.

FLOORS = "(forall i: int :: 0 <= i < |calls| ==> V_Floor(calls[i]))"
ROSTER = "(forall n: int :: 0 <= n < |xs| ==> V_Proper(xs[n]))"
SH = "seq<T_Shift>"
Q_LIFT = [
    ("AnyAheadSome", form("AnyAheadSome", ["calls", "d", "at"], [S, "T_Dir", "int"], FLOORS, "f_any_ahead(calls, d, at)",
                          "((exists k: int :: 0 <= k < |calls| && f_ahead(d, at, calls[k])) || (exists c: int :: c in calls && f_ahead(d, at, c)))", "|calls|")),
    ("NoCloserAll", form("NoCloserAll", ["calls", "d", "at", "f"], [S, "T_Dir", "int", "int"], FLOORS, "f_no_closer(calls, d, at, f)",
                         "(forall k: int :: 0 <= k < |calls| ==> !(f_ahead(d, at, calls[k]) && f_strictly(d, calls[k], f)))", "|calls|")),
]
Q_SHIFT = [
    ("FreeOfAll", form("FreeOfAll", ["s", "xs", "j"], ["T_Shift", SH, "int"], ROSTER + " && 0 <= j <= |xs|", "f_free_of(s, xs, j)",
                       "(forall k: int :: j <= k < |xs| ==> !f_clash(s, xs[k]))", "|xs| - j")),
    ("RestedAll", form("RestedAll", ["xs", "i"], [SH, "int"], ROSTER + " && 0 <= i <= |xs|", "f_rested(xs, i)",
                       "(forall k: int :: i <= k < |xs| ==> f_free_of(xs[k], xs, k + 1))", "|xs| - i")),
    ("CalmRowsAll", form("CalmRowsAll", ["xs", "k", "i"], [SH, "int", "int"], ROSTER + " && 0 <= k <= i <= |xs|", "f_calm_rows(xs, k, i)",
                         "(forall r: int :: k <= r < i ==> f_free_of(xs[r], xs, r + 1))", "i - k")),
    ("QuietAll", form("QuietAll", ["xs", "i", "a", "b"], [SH, "int", "int", "int"], ROSTER + " && 0 <= i < |xs| && 0 <= a <= b <= |xs|",
                      "f_quiet(xs, i, a, b)", "(forall c: int :: a <= c < b ==> !f_clash(xs[i], xs[c]))", "b - a")),
]
Q_CARET_LIST = [("NoneAllowedAll", ""), ("NoneNewerAll", Q_CARET)]
Q_WRAP = [
    ("EachFitsAll", form("EachFitsAll", ["words", "w"], [S, "int"], "(forall i: int :: 0 <= i < |words| ==> V_Word(words[i]))",
                         "f_each_fits(words, w)", "(forall k: int :: 0 <= k < |words| ==> words[k] <= w)", "|words|")),
    ("AllFitAll", form("AllFitAll", ["lines", "w"], ["seq<seq<int>>", "int"], "(forall i: int :: 0 <= i < |lines| ==> V_Line(lines[i]))",
                       "f_all_fit(lines, w)", "(forall k: int :: 0 <= k < |lines| ==> f_width(lines[k]) <= w)", "|lines|")),
]
Q_BREAKER = [
    ("NoFailureAll", form("NoFailureAll", ["events"], ["seq<T_Timed>"], "", "f_no_failure(events)",
                          "(forall k: int :: 0 <= k < |events| ==> events[k].d_ev != C_Failure)", "|events|")),
]
OTHERS = [
    ("companions/stress.caret_pick.forms.dfy", "examples/stress/caret_pick.rule", "  BestStep(v_req, v_have);", ["best"], Q_CARET_LIST),
    ("companions/stress.lift_next_stop.forms.dfy", "examples/stress/lift_next_stop.rule", "  NearestStep(v_calls, v_d, v_at);", ["nearest"], Q_LIFT),
    ("companions/variants.lift_next_stop.forms.dfy", "examples/variants/lift_next_stop.rule", "  NearestStep(v_calls, v_d, v_at);", ["nearest"], Q_LIFT),
    ("companions/stress.shift_rest.forms.dfy", "examples/stress/shift_rest.rule", "  FindStep(v_xs, v_i, v_j);", ["find"], Q_SHIFT),
    ("proving/unfamiliar.02_circuit_breaker.forms.dfy", "examples/unfamiliar/02_circuit_breaker.rule", None, ["main"], Q_BREAKER),
    ("proving/unfamiliar.04_line_wrap.forms.dfy", "examples/unfamiliar/04_line_wrap.rule", None, ["main", "wrap"], Q_WRAP),
    ("proving/unfamiliar.04_line_wrap.forms.main_only.dfy", "examples/unfamiliar/04_line_wrap.rule", None, ["main"], Q_WRAP),
]


def others(scratch):
    rows = []
    for file, source, hint, functions, forms in OTHERS:
        base = emit(source)
        _, base_summary, base_seconds = backend(base, scratch, "base.dfy")
        text = base
        if hint:
            # Drops the companion: its declarations at the end and the call it adds to one body.
            text = text[:text.index("// Checked proof hints from")]
            start = text.index(hint)
            text = text[:start] + text[text.index("\n", start) + 1:]
        comment, calls = use(*[name for name, _ in forms])
        for fn in functions:
            m = re.search(r"/\*@%s\*/.*?\n\{\n" % fn, text, re.S)
            text = text[:m.end()] + "  // added: %s\n  %s\n" % (comment, calls) + text[m.end():]
        text = text.rstrip("\n") + "\n\n" + "\n".join(t for _, t in forms if t)
        os.makedirs(os.path.dirname(os.path.join(HERE, file)), exist_ok=True)
        with open(os.path.join(HERE, file), "w") as f:
            f.write(text)
        after, summary, seconds = backend(text, scratch, os.path.basename(file))
        rows.append((file, base_summary, base_seconds, summary, seconds))
    return rows


# ---- Building ----

def apply(text, additions):
    """Returns the emitted text with the additions. Insertions before one anchor keep their order."""
    tails, seen = [], set()
    for a in additions:
        if a in seen:
            continue
        seen.add(a)
        if a[0] == "tail":
            tails.append(a[1])
        elif a[0] == "replace":
            _, old, new, comment = a
            assert text.count(old) == 1, old
            text = text.replace(old, "  // added: %s\n%s" % (comment, new))
        else:
            _, anchor, comment, line = a
            assert text.count(anchor) == 1, anchor
            text = text.replace(anchor, "  // added: %s\n  %s\n%s" % (comment, line, anchor))
    if tails:
        text = text.rstrip("\n") + "\n\n" + "\n".join(t.strip("\n") + "\n" for t in tails)
    return text


def added_lines(base, text):
    """Lines added, not counting the marker comments."""
    extra = text.splitlines()
    for line in base.splitlines():
        if line in extra:
            extra.remove(line)
    return len([l for l in extra if l.strip() and not l.strip().startswith("//")])


def main():
    rows = []
    with tempfile.TemporaryDirectory(prefix="v1survey.") as scratch:
        for p in PROGRAMS:
            base = emit(p["source"])
            blocks, _, base_seconds = backend(base, scratch, "base.dfy")
            everything = []
            targets = dict(p["obligations"])
            targets.update(p["extra"])
            for name, (names, probe, klass) in targets.items():
                additions = [a for n in names for a in p["additions"][n]]
                if name in p["obligations"]:
                    everything += additions
                text = apply(base, additions)
                file = "%s.%s.dfy" % (p["prefix"], name)
                with open(os.path.join(HERE, file), "w") as f:
                    f.write(text)
                was_open = any(re.search(probe, b) for b in blocks)
                after, summary, seconds = backend(text, scratch, file)
                still = any(re.search(probe, b) for b in after)
                rows.append((file, klass, was_open, not still, len(after), added_lines(base, text), base_seconds, seconds, summary))
            if len(p["obligations"]) > 1:
                text = apply(base, everything)
                file = "%s.all.dfy" % p["prefix"]
                with open(os.path.join(HERE, file), "w") as f:
                    f.write(text)
                after, summary, seconds = backend(text, scratch, file)
                rows.append((file, "-", True, not after, len(after), added_lines(base, text), base_seconds, seconds, summary))
        more = others(scratch)
    print("file | class | open before | closed | errors left | lines added | seconds before | seconds after | backend")
    for r in rows:
        print("%s | %s | %s | %s | %d | %d | %.1f | %.1f | %s" % r)
    print()
    print("file | backend before | seconds before | backend after | seconds after")
    for r in more:
        print("%s | %s | %.1f | %s | %.1f" % r)
    return 0 if all(r[2] and r[3] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
