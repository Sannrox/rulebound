# Status

0.1 to 0.7 and 0.9 are closed, 0.8 is deferred. 1.0 has its suite and its readiness review, and what is left of it waits for the owner. To resume, say 'Continue developing the language'.

## Baseline 2026-12-28

- `cargo test` passes 101 unit tests, 8 replay tests over 1819 recorded cases, 3 tests of a simulated host and 2 that run the README and the guide. `cargo clippy --all-targets -- -D warnings` is clean.
- The fixed 17 programs prove 15. `bracket_scan` and `parcel_check_digit` are unresolved. The ten unfamiliar programs prove 4.
- The 16 comparison copies under `examples/variants/` prove 15. Only `bracket_scan` is unresolved. They are reported apart from the 27.
- With a copy in place of its original, 26 of the 27 programs prove, with 1 open obligation where there were 20.
- The ten programs of the study under `examples/unseen/` all prove, and so do two copies of them. Of their ten wrong versions `test` finds all and `prove` 7.
- `examples/real/lease.rule` is the contract of code in use, a lease library. It proves, and it gave the answer of the library in each of 6000 recorded decisions. See [a real program](design/real.md).
- `examples/rules/` holds two larger rules, approvals and windows. Both prove. `test` misses one of three wrong claims about them. See the [notes](examples/rules/README.md).
- The earlier cases replay byte for byte, apart from the changes each record lists.

## Current task

The [1.0 plan](roadmap/1.0-stable.md), task K6. It needs the owner, see the first item below. No task is left that does not.

Since 2026-12-21 the agent makes owner decisions under the rule in [decisions](decisions/README.md) and logs each one there.

## Waiting for the owner

- **1.0.** Whether to give the [promise](design/compatibility.md), of which only a draft exists. The [readiness review](design/readiness.md) advises against it while the meaning is not frozen and no real store was tested. The license is settled: Apache-2.0.
- **Output text chosen in C2, M2 and A2.** The records were silent on some wordings, such as `check name: x is already bound`. They are listed in the three entries of the [0.3 plan](roadmap/0.3-expressiveness.md) and stand unless changed.
- **Agent decisions.** The eight a freeze would lock in were settled by the owner on 2026-12-28, see the end of [decisions](decisions/README.md). One of them, 1.0 without imports, is to be tested with a larger program before a freeze. The table there holds the others, which can be undone at any time.
- **Companion attachment.** Kept by name through 0.3 by an agent decision, see [decisions](decisions/README.md). The rule itself is still open: a companion applies to any program that defines the functions it names and is skipped without a message when one is missing.
- **Other candidates from X1.** The [0.3 plan](roadmap/0.3-expressiveness.md) lists them. The lemma and measure candidate is now the 0.4 plan.

## First commands

```
git config core.hooksPath .githooks
scripts/check
cargo build --release
cargo test
cargo clippy --all-targets -- -D warnings
target/release/rulebound prove examples/stress/shift_rest.rule
GOLDEN_FILTER=stress.shift_rest cargo test --test golden
```

`prove` and its tests need the proof backend. It is found through the `BACKEND` variable, then under `.tmp/spikes`, then as an installed command.

## Layout

- `scripts/check` runs format, lint and all tests. `.githooks/pre-commit` runs it on `git commit`, but not on a clean merge, a cherry-pick or a revert.
- `src/` is the crate. `proofs/` holds the reviewed proof companions, which are built into the binary.
- `examples/`, `examples/stress/` and `examples/unfamiliar/` hold the 27 programs. `examples/unseen/` holds the ten programs of the study, their wrong versions and two copies. `examples/real/` holds a contract of code in use and `examples/rules/` two larger rules, each with wrong claims about them. `examples/variants/` holds 16 comparison copies that use what 0.3 added. They are changed programs and are reported apart from the 27.
- `decisions/` holds the records. `decisions/sketches/` holds the rewritten programs and backend files behind the three records of 0.3, and under `verification` the survey of open obligations with a script that rechecks it. They are evidence and no tool reads them. One script there, `collection/variants/variants.py`, regenerates the four translation forms that were compared.
- `tests/host.rs` runs three programs under a simulated host.
- `tests/golden/cases` holds the recorded cases and `tests/golden.rs` replays them. An intended change of behavior is recorded with `GOLDEN_BLESS=1`, as the head of that file describes.
- `target/` is the build directory. `.tmp/` is ignored by version control and holds local tools and raw data.

## Updating next session

Rerun the commands in [benchmarks/README.md](benchmarks/README.md) before changing a baseline number, then change the date. Set the next task ID and rewrite the blockers. Tick finished boxes in the milestone plan only.
