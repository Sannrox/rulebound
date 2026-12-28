# Readiness review for 1.0

Done on 2026-12-27 by the agent, for task K4 of the [1.0 plan](../roadmap/1.0-stable.md).

**Verdict. Ready for its author and for trying out on decisions that are reviewed anyway. Not ready to be promised to others.** The language and the checker hold up. What is missing is around them: a tested store.

## Must be settled before a release

| Gap | Why it matters | Who |
|---|---|---|
| The meaning is not frozen | See the [draft](compatibility.md) | Owner |

The license was settled on 2026-12-28: Apache-2.0. Settled on 2026-12-27, after the owner agreed: the project is a repository where `git commit` runs every check, `prove` warns when the backend is not the tested version 4.11.0, and the companions are built into the binary, so it can be moved and reads none while it runs. A private remote holds a copy of what was pushed. A backend that states a false version is believed. A backend that is a script with a child of its own can leave that child running after a timeout, and what a backend prints is held in memory without a limit.

## What was checked

| Question | Result |
|---|---|
| Does the specification match the tool? | 115 statements were run as [small programs](../decisions/sketches/readiness/spec.py). All match, among them precedence, division, slices, ranges, coverage, shadowing, cycles and refinements. |
| Are earlier programs unchanged? | None of the 27 programs of 0.1 to 0.4 was modified after 20 December 2026, by file date, and all replay as recorded. |
| Can a text make the tool panic? | None did in 3.6 million mutated sources. 3 MB of random characters and 200000 nested brackets end in a message. Arguments and companions were not mutated. |
| Does a proved program ever fail? | None of 2062 proved mutants of the corpus has a failing input at a bound of 4000. One of the last 323 could not be searched to the end, and the first 1741 were run without counting that. See the [benchmark guide](../benchmarks/README.md). |
| Is a broken backend taken for a proof? | No. One that prints nothing, one that fails and one that reports too few results all end as unresolved. So do a missing one and a temporary directory that cannot be written. A backend that lies in full is believed. |
| Do runs disturb each other? | Six proofs at once gave the same output. |
| What does a killed run leave? | One private directory, and a backend that runs on until it is done, at most 300 seconds. With a large program it was still running after 30 seconds. See the [runner notes](runner.md). |
| Does it install? | Yes, offline from a clean copy, see the [0.9 plan](../roadmap/0.9-tooling.md). |
| Can a host use it for shared state? | Yes under its [duties](host.md), in a simulation. No real store was tried. |

## Limits a user will meet

| Program | Cost |
|---|---|
| 1500 functions with a guarantee each | `check` 0.01 s, `test` 2 s, `prove` 41 s and 594 MB |
| A chain of 20000 functions | `check` 15 s, since its time grows with the square of the number of functions |
| 400 functions that never end | `test` 11 s |

- The [programs](../decisions/sketches/readiness/cost.py) behind the table are kept.
- One call has 100000 steps. `prove` stops the backend after 300 seconds.
- Nothing limits the time of `check` and `test` as a whole. A service that takes programs from strangers has to set its own limit, end the whole process group when it is reached, and remove what is left in its temporary directory.
- One mistake withholds every proof of its file.
- 1 of the 27 earlier programs is unproved even with a copy in place of its original, and 8 are unproved as they stand.

- Everything here ran on one machine and one platform. Since 2026-12-28 the test suite also runs on Linux and macOS for every change.

## Going back

The tool stores nothing, so an older binary works on the same files. It can be built from any commit since 2026-12-27. Nothing before that was kept.
