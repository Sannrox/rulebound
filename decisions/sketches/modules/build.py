"""Rebuilds the module sketches from examples/unseen and prints the counts used in decisions/after-unseen.md.

Usage: python3 build.py PROJECT_DIR. Writes one-file/ and use/ next to this script, and the flattened
form of each `use` program to a fresh temporary directory whose path it prints. No tool reads the sketches.
"""
import os, re, sys, tempfile

root, here = sys.argv[1], os.path.dirname(os.path.abspath(__file__))


def blocks(name):
    """Top level declarations of a study program, each with the comment lines above it."""
    out, lead = [], []
    for line in open(f"{root}/examples/unseen/{name}.rule").read().splitlines():
        if line.startswith("//"):
            lead.append(line)
        elif not line.strip():
            if lead:
                out.append(("note", "", "\n".join(lead)))
                lead = []
        elif line[0] != " ":
            kind = line.split()[0]
            key = re.match(r"(?:fn|type) (\w+)", line)
            out.append((kind, key[1] if key else "", "\n".join(lead + [line])))
            lead = []
        else:
            kind, key, text = out[-1]
            out[-1] = (kind, key, "\n".join([text] + lead + [line]))
            lead = []
    return out


def bare(text):
    return "\n".join(l for l in text.splitlines() if l.strip() and not l.strip().startswith("//"))


def count(text):
    return len([l for l in bare(text).splitlines() if not l.startswith("example")])


def rename(text, names):
    code = "\n".join(l for l in text.splitlines())
    for old, new in names.items():
        code = re.sub(rf"\b{old}\b", new, code)
    return code


def show(bs):
    out, last = [], None
    for kind, _, text in bs:
        if last and not (kind == last and kind in ("type", "example")):
            out.append("")
        out.append(text)
        last = kind
    return "\n".join(out) + "\n"


GROUPS = {
    "claims": (["02_claim_split", "03_claim_batch"],
               [{"main": "split"}, {"main": "settle"}]),
    "pharmacy": (["04_dose_check", "05_interaction", "06_refill"],
                 [{"main": "dose", "right": "dose_right", "Decision": "DoseDecision"},
                  {"main": "interaction", "right": "interaction_right", "Decision": "Interaction"},
                  {"main": "refill", "right": "refill_right", "Decision": "RefillDecision"}]),
}
MAINS = {
    "claims": """
type Ask = Single(Plan, Year, Cents) | Night(Plan, Year, List<Bill>)
type Reply = Shared(Split) | Settled(Run)

fn main(ask: Ask) -> Reply
  requires valid(ask)
  match ask
    Single(plan, year, bill) => Shared(split(plan, year, bill))
    Night(plan, year, bills) => Settled(settle(plan, year, bills))

fn valid(ask: Ask) -> Bool
  match ask
    Single(plan, year, _) => sound(plan, year)
    Night(plan, year, bills) => sound(plan, year) and once_each(bills)
""",
    "pharmacy": """
type Ask = Dose(Patient, Limits, List<Order>, Order) | Clash(List<Rule>, List<Order>, Order) | Refill(Prescription, List<Int>, Int)
type Reply = Dosed(DoseDecision) | Checked(Interaction) | Refilled(RefillDecision)

fn main(ask: Ask) -> Reply
  requires valid(ask)
  match ask
    Dose(pt, lim, orders, o) => Dosed(dose(pt, lim, orders, o))
    Clash(rules, orders, new) => Checked(interaction(rules, orders, new))
    Refill(p, fills, today) => Refilled(refill(p, fills, today))

fn valid(ask: Ask) -> Bool
  match ask
    Dose(_, lim, _, o) => lim.drug == o.drug
    Clash(_, _, _) => true
    Refill(_, fills, today) => latest_first(fills) and all(f in fills, f <= today)
""",
}
flat = tempfile.mkdtemp(prefix=f"modules.{os.getpid()}.")
for group, (names, renames) in GROUPS.items():
    files = [blocks(n) for n in names]
    # One file: every declaration once, clashing names renamed. A `main` over a variant picks the decision.
    seen, merged = {}, []
    for bs, names_map in zip(files, renames):
        for kind, key, text in bs:
            text = rename(text, names_map)
            key = names_map.get(key, key)
            if kind in ("fn", "type"):
                if key in seen:
                    # The first file states the stronger contract where two copies differ.
                    if bare(seen[key]) != bare(text):
                        print("differs:", group, key)
                    continue
                seen[key] = text
            merged.append((kind, key, text))
    one = show(merged) + MAINS[group]
    open(f"{here}/one-file/{group}.rule", "w").write(one)
    # Use: declarations equal in two or more files move to a shared file.
    where = {}
    for i, bs in enumerate(files):
        for kind, key, text in bs:
            if kind in ("fn", "type"):
                where.setdefault((kind, key, bare(text)), []).append((i, text))
    shared = {k: v[0][1] for k, v in where.items() if len(v) > 1}
    common = show([(k[0], k[1], t) for k, t in shared.items()])
    open(f"{here}/use/{group}_shared.rule", "w").write(common)
    total = count(common)
    for n, bs in zip(names, files):
        kept = [b for b in bs if (b[0], b[1], bare(b[2])) not in shared]
        body = f'use "{group}_shared.rule"\n\n' + show(kept)
        open(f"{here}/use/{n}.rule", "w").write(body)
        open(f"{flat}/{n}.rule", "w").write(common + "\n" + show(kept))
        total += count(body)
    before = sum(count(open(f"{root}/examples/unseen/{n}.rule").read()) for n in names)
    print(f"{group}: lines {before}, one file {count(one)}, use {total}; shared {', '.join(k[1] for k in shared)}")
print(flat)
