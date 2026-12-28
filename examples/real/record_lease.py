# Lets lease.rule decide a fixed set of cases around every boundary and prints one line for each.
# The lease library replays these lines in its own tests. Record them again when lease.rule changes.
# Run: python3 examples/real/record_lease.py > decisions.txt
import itertools
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, "../../target/release/rulebound")
MAX = 2**64 - 1

SLOTS = [(0, None), (3, None), (MAX - 1, None), (MAX, None)]
SLOTS += [(3, (1, 3, 0)), (3, (1, 3, 10)), (3, (1, 3, MAX)), (MAX, (1, MAX, 10))]
NOWS = [0, 9, 10, 11, MAX - 5]
TTLS = [0, 1, 10, MAX]


def commands(last):
    for holder, ttl in itertools.product([1, 2], TTLS):
        yield f"Acquire({holder}, {ttl})"
    for holder, token in itertools.product([1, 2], sorted({max(last - 1, 0), last})):
        yield f"Release({holder}, {token})"
        for ttl in TTLS:
            yield f"Renew({holder}, {token}, {ttl})"


def slot_text(last, hold):
    held = "Free" if hold is None else "Held({}, {}, {})".format(*hold)
    return f"Slot {{ last_token = {last}, hold = {held} }}"


def plain(term):
    """A term of the contract as plain words: Slot { last_token = 3, hold = Free } is '3 free'."""
    return " ".join(w.lower() for w in re.findall(r"\w+", term) if w not in ("Slot", "last_token", "hold", "Held"))


def decide(case):
    (last, hold), command, now = case
    slot = slot_text(last, hold)
    args = [TOOL, "run", os.path.join(HERE, "lease.rule"), slot, command, str(now)]
    done = subprocess.run(args, capture_output=True, text=True, check=True)
    found = re.fullmatch(r"Step \{ slot = (Slot \{.*?\}), answer = (.*) \}", done.stdout.strip())
    return f"{plain(slot)} | {plain(command)} at {now} | {plain(found[2])} | {plain(found[1])}"


CASES = [(slot, command, now) for slot in SLOTS for now in NOWS for command in commands(slot[0])]
with ThreadPoolExecutor(4) as pool:
    print("\n".join(dict.fromkeys(pool.map(decide, CASES))))
