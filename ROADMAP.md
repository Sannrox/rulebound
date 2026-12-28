# Roadmap

Current position and the next task live in [STATUS.md](STATUS.md). Detailed plans are [0.2 usability](roadmap/0.2-usability.md), [0.3 expressiveness](roadmap/0.3-expressiveness.md), [0.4 verification](roadmap/0.4-verification.md), [0.5 modules](roadmap/0.5-modules.md), [0.6 state](roadmap/0.6-state.md), [0.7 effects](roadmap/0.7-effects.md), [0.9 tooling](roadmap/0.9-tooling.md) and [1.0 stable ground](roadmap/1.0-stable.md). Decisions are indexed in [decisions](decisions/README.md) and measurement is described in the [benchmark guide](benchmarks/README.md). Gates are in [PRINCIPLES.md](PRINCIPLES.md).

The goal of the language is in [VISION.md](VISION.md).

## Reuse decision

- **Job.** Give the milestone sequence one home that links to plans and evidence without duplicating them.
- **Verdict.** Reuse the existing design notes, the stress report and the status file. Add no new tracker.
- **Edge.** This file holds order and provisional rows only. Task state lives in milestone plans.
- **Search.** Checked the design notes and stress report for existing sequencing. The 0.2 scope list there is the source for the 0.2 order below.

## Milestones

| Version | State | Scope |
|---|---|---|
| 0.1 | Completed | Foundations. Pure decisions, checked interpreter, bounded generated tests and proof backend. |
| 0.2 | Completed | Generated inputs, checked proof companions and an independent ten program study. Local bindings were deferred by the owner. |
| 0.3 | Completed | Host port to one Rust crate. Collection operations, pattern matching and arithmetic, each decided in a record, built, reviewed and measured on comparison copies. Functions fall from 205 to 175 over the 27 programs and open obligations from 20 to 11. No new binding form. |
| 0.4 | Completed | Verification. Two proof helps the backend checks, clearer proof messages, generated inputs for every row, and a step budget that covers long and shared values. With a copy in place of its original, 26 of 27 programs prove where 19 did, and one companion is in use where four were. No new syntax. |
| 0.5 | Completed | A study of ten unseen programs, which all prove. It showed no need for modules, imports or generics, so [none are built](decisions/after-unseen.md). The default bound of `test` is 500. |
| 0.6 | Completed | State. No new form. The [duties of a host](design/host.md) and a simulated host that runs three programs through every order of crashes, retries and races. |
| 0.7 | Completed | External effects. No new form. Authors return every effect in a type of its own, and readers found all of them from signatures. |
| 0.8 | Deferred | Performance. No program is slow enough. Opens again when a needed program takes over a minute to prove. |
| 0.9 | Completed | Tooling. The crate installs from source and editors list what `check` reports. No library packages, since programs share no files. |
| 1.0 | In progress | The [plan](roadmap/1.0-stable.md). Freezing the meaning waits for the owner. |

## Later milestones

Each row is provisional and changes when the milestone before it closes. No row grows the grammar unless the owner approves it. The rows 0.5 to 0.9 stood here until they closed on 2026-12-27, and their plans quote the exit evidence they were measured against. When 0.3 closed, the agent swapped verification and modules under the owner's rule of 2026-12-21, see the [scope decision](decisions/0.4-scope.md). Verification was the 0.5 row with the motive "five programs remain unresolved" and is now 0.4.

| Version | Motivation | Trigger or dependency | Outcome | Scope limit | Exit evidence |
|---|---|---|---|---|---|
| 1.0 Frozen semantics, compatibility, production | Users need stable ground | Exit evidence of 0.1 to 0.9 recorded, except for 0.8, which is deferred | Frozen semantics and a compatibility suite | No new features | Every earlier example passes unchanged and a production readiness review is recorded |
