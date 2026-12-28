"""Generates the four translation variants of each sketch from one table of quantifier sites.

T1 index form, inline test (the table in the record). T2 element form for list binders.
T3 index form with the test named as a ghost predicate. T4 element form with a named test.
Range binders have no element form, so T2 keeps them as T1 and T4 keeps them as T3.
Usage: variants.py SKETCH_DIR OUT_DIR
"""
import pathlib, sys

SRC, OUT = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)

def rng(q, var, lo, hi, test, frees=(), req=()):
    return dict(kind="range", q=q, var=var, lo=lo, hi=hi, test=test, frees=frees, req=req)

def elem(q, k, var, ty, xs, test, frees=(), req=()):
    return dict(kind="elem", q=q, k=k, var=var, ty=ty, xs=xs, test=test, frees=frees, req=req)

SITES = {
"02_circuit_breaker": [
  rng("forall", "v_i", "0", "|v_events|", "((@ == 0) || (v_events[(@ - 1)].d_at <= v_events[@].d_at))",
      [("v_events", "seq<T_Timed>")]),
  elem("forall", "k1", "v_e", "T_Timed", "v_events", "(@.d_ev != C_Failure)"),
],
"03_election_tally": [
  rng("forall", "v_c", "0", "v_k", "((@ == v_w) || (f_count(v_ballots, @) < f_count(v_ballots, v_w)))",
      [("v_ballots", "seq<int>"), ("v_w", "int"), ("v_k", "int")]),
  elem("forall", "k1", "v_b", "int", "v_ballots", "((0 <= @) && (@ < v_n))", [("v_n", "int")]),
  rng("forall", "v_c", "0", "v_n", "(v_result[@] == f_count(v_ballots, @))",
      [("v_result", "seq<int>"), ("v_ballots", "seq<int>"), ("v_n", "int")], ["@ < |v_result|"]),
  elem("forall", "k2", "v_b", "int", "v_ballots", "((0 <= @) && (@ < v_n))", [("v_n", "int")]),
],
"04_line_wrap": [
  rng("forall", "v_i", "0", "|v_lines|",
      "((@ == 0) || ((|v_lines[@]| > 0) && (((f_width(v_lines[(@ - 1)]) + 1) + v_lines[@][0]) > v_w)))",
      [("v_lines", "seq<seq<int>>"), ("v_w", "int")],
      ["(forall i: int :: 0 <= i < |v_lines| ==> V_Line(v_lines[i]))"]),
  elem("forall", "k1", "v_x", "int", "v_words", "(@ <= v_w)", [("v_w", "int")]),
  elem("forall", "k2", "v_line", "seq<int>", "v_result", "(f_width(@) <= v_w)", [("v_w", "int")], ["V_Line(@)"]),
  elem("forall", "k3", "v_x", "int", "v_words", "(@ <= v_w)", [("v_w", "int")]),
  elem("forall", "k4", "v_line", "seq<int>", "v_result", "(f_width(@) <= v_w)", [("v_w", "int")], ["V_Line(@)"]),
],
"06_access_policy": [
  elem("exists", "k1", "v_rule", "T_Rule", "v_rules", "(f_applies(@, v_req) && (@.d_effect == v_effect))",
       [("v_req", "T_Request"), ("v_effect", "T_Effect")]),
],
"08_config_merge": [
  rng("forall", "v_k", "v_i", "|v_base|",
      "((@ in v_clashes) == f_is_conflict(f_merge3(v_base[@], v_ours[@], v_theirs[@])))",
      [("v_base", "seq<T_Setting>"), ("v_ours", "seq<T_Setting>"), ("v_theirs", "seq<T_Setting>"), ("v_clashes", "seq<int>"), ("v_i", "int")],
      ["0 <= @", "((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))"]),
  rng("forall", "v_k", "0", "|v_base|",
      "(v_ms[@] == f_settled(f_merge3(v_base[@], v_ours[@], v_theirs[@]), v_base[@]))",
      [("v_base", "seq<T_Setting>"), ("v_ours", "seq<T_Setting>"), ("v_theirs", "seq<T_Setting>"), ("v_ms", "seq<T_Setting>")],
      ["((|v_ours| == |v_base|) && (|v_theirs| == |v_base|))", "(|v_ms| == |v_base|)"]),
  elem("forall", "k1", "v_c", "int", "v_cs", "((0 <= @) && (@ < |v_base|))", [("v_base", "seq<T_Setting>")]),
  elem("forall", "k2", "v_c", "int", "v_result.d_clashes", "((v_i <= @) && (@ < |v_base|))",
       [("v_i", "int"), ("v_base", "seq<T_Setting>")]),
],
"10_packet_reassembly": [
  rng("forall", "v_i", "0", "|v_xs|", "(v_xs[@] !in v_xs[(@ + 1)..])", [("v_xs", "seq<int>")]),
  elem("forall", "k1", "v_x", "int", "v_w.d_held", "(@ > v_w.d_next)", [("v_w", "T_Raw")]),
  rng("forall", "v_s", "v_w.d_next", "v_result.d_next", "(@ in (v_w.d_held + [v_seq]))",
      [("v_w", "T_Raw"), ("v_seq", "int"), ("v_result", "T_Raw")]),
  elem("forall", "k2", "v_x", "int", "(v_w.d_held + [v_seq])", "((@ < v_result.d_next) || (@ in v_result.d_held))",
       [("v_result", "T_Raw")]),
  elem("forall", "k3", "v_x", "int", "v_result.d_held", "(@ in (v_w.d_held + [v_seq]))",
       [("v_w", "T_Raw"), ("v_seq", "int")]),
  elem("forall", "k4", "v_x", "int", "v_held", "(@ > (v_next - 1))", [("v_next", "int")]),
  rng("forall", "v_s", "v_next", "v_result.d_next", "(@ in v_held)", [("v_held", "seq<int>"), ("v_next", "int"), ("v_result", "T_Raw")]),
  elem("forall", "k5", "v_x", "int", "v_held", "((@ < v_result.d_next) || (@ in v_result.d_held))",
       [("v_result", "T_Raw")]),
  elem("forall", "k6", "v_x", "int", "v_result.d_held", "(@ in v_held)", [("v_held", "seq<int>")]),
],
}

def join(q):
    return "==>" if q == "forall" else "&&"

def text(site, form, name):
    """The quantifier of one site in one form, and the predicate it needs, if any."""
    q, test, j = site["q"], site["test"], join(site["q"])
    named = form in ("T3", "T4")
    args = ", ".join(n for n, _ in site["frees"])
    decl = ", ".join(f"{n}: {t}" for n, t in site["frees"])
    def body(bound):
        if not named:
            return test.replace("@", bound)
        return f"{name}({bound}{', ' if args else ''}{args})"
    if site["kind"] == "range":
        v, lo, hi = site["var"], site["lo"], site["hi"]
        out = f"({q} {v}: int :: {lo} <= {v} < {hi} {j} {body(v)})"
        requires = [f"{lo} <= {v} < {hi}"] + [r.replace("@", v) for r in site["req"]]
        param = f"{v}: int"
    else:
        k, v, ty, xs = site["k"], site["var"], site["ty"], site["xs"]
        if form in ("T2", "T4"):
            out = f"({q} {v}: {ty} :: {v} in {xs} {j} {body(v)})"
        else:
            out = f"({q} {k}: int :: 0 <= {k} < |{xs}| {j} {body(f'{xs}[{k}]')})"
        requires = [r.replace("@", v) for r in site["req"]]
        param = f"{v}: {ty}"
    pred = None
    if named:
        lines = [f"ghost predicate {name}({param}{', ' if decl else ''}{decl})"]
        lines += [f"  requires {r}" for r in requires]
        lines += ["{", f"  {test.replace('@', site['var'])}", "}"]
        pred = "\n".join(lines)
    return out, pred

for stem, sites in SITES.items():
    base = (SRC / f"{stem}.dfy").read_text()
    for form in ("T1", "T2", "T3", "T4"):
        out, preds = base, []
        for n, site in enumerate(sites, 1):
            old, _ = text(site, "T1", "")
            if base.count(old) != 1:
                sys.exit(f"{stem}: site {n} occurs {base.count(old)} times: {old}")
            new, pred = text(site, form, f"q{n}")
            out = out.replace(old, new)
            if pred:
                preds.append(pred)
        if preds:
            out += "// Tests named so that each quantifier body is one application.\n" + "\n".join(preds) + "\n"
        if form == "T1":
            assert out == base
        (OUT / f"{stem}.{form}.dfy").write_text(out)
print("ok")
