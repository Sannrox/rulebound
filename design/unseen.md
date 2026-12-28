# Unseen programs for 0.5 (U1)

Ten programs under `examples/unseen/` were written on 2026-12-26 by a fresh agent that had never seen the project. It had the [specification](specification.md), the gallery and the binary, in a workspace outside the project. Two groups of three share a domain, so that sharing definitions had a fair chance to matter. Two programs decide over stored state that others also change, and two depend on an outside service.

**The author's own report is missing.** The agent stopped twice before writing it. The programs, the wrong versions and the script that makes them are the author's work. Everything below was counted by the orchestrator from the files, on 2026-12-27. What the author tried and gave up on the way is not known, so this report ranks no friction the way the [first study](unfamiliar.md) did.

## Results

All ten pass `check` and `test`, and all ten prove, without a companion. In the first study 4 of 10 did, before the forms of 0.3 and the proof help of 0.4. The domains differ, so the two numbers are a sign and no measurement of those changes.

| Program | Functions | Lines | Examples | Admitted | Prove, seconds | Left as a comment |
|---|---|---|---|---|---|---|
| 01_claim_coverage | 8 | 39 | 7 | 2031 | 1.1 | 1 |
| 02_claim_split | 7 | 39 | 6 | 1274 | 2.7 | 1 |
| 03_claim_batch | 12 | 72 | 7 | 1718 | 2.7 | 2 |
| 04_dose_check | 14 | 79 | 7 | 4518 | 1.3 | 1 |
| 05_interaction | 11 | 49 | 7 | 3250 | 1.7 | 1 |
| 06_refill | 8 | 42 | 8 | 1796 | 1.0 | 2 |
| 07_coupon | 12 | 72 | 8 | 3036 | 1.4 | 3 |
| 08_job_lease | 19 | 128 | 10 | 4382 | 2.2 | 3 |
| 09_label_booking | 17 | 95 | 9 | 3162 | 2.0 | 4 |
| 10_exchange_rate | 24 | 128 | 8 | 4891 | 2.6 | 3 |
| Total | 132 | 743 | 77 | 30058 | 18.7 | 21 |

Lines are lines of code without comments and examples. Admitted calls are counted at a bound of 250.

## Wrong versions

Each program has a wrong version under `examples/unseen/wrong/`, without examples, so that only generated inputs can find the mistake. The versions of 03 and 10 were older than their programs and were made again with the author's script. None proves.

| Program | Mistake | `test`, bound 250 | `test`, bound 500 | `prove`, bound 250 | `prove`, bound 500 |
|---|---|---|---|---|---|
| 01 | Filing deadline off by one day | missed | found | open | open |
| 02 | Yearly maximum forgotten | found | found | found | found |
| 03 | Every bill split from the first year | missed | found | open | found |
| 04 | Earlier orders ignored | found | found | found | found |
| 05 | Stops at the first clash | missed | found | open | open |
| 06 | Supply carried over is ignored | found | found | open | found |
| 07 | One discount too many | found | found | found | found |
| 08 | Finish without comparing the token | found | found | found | found |
| 09 | Books again while in doubt | found | found | found | found |
| 10 | Quorum counts failed answers | missed | missed | open | open |
| Found | | 6 of 10 | 9 of 10 | 5 of 10 | 7 of 10 |

- "Open" means that `prove` names the failing obligation and has no input to show for it.
- 10 needs three failed answers from three different providers. A bound of 8000 does not reach it. `test` does say `1 of 6 rows not taken: line 69` for `main`. A recorded example with such answers fails: `median` is called with an empty list. Since the [third pass](../decisions/generated-inputs.md) of 2026-12-27 `test` finds it at the default bound.

## Definitions copied between files

| Files | Copied word for word | Lines |
|---|---|---|
| 02, 03 | Types `Cents`, `Percent`, `Plan`, `Year`, `Split`. Functions `sound`, `open_deductible`, `owed`, `member_share` | 16 |
| 04, 05, 06 | Types `Order`, `Positive` in all three, `Natural` in 04 and 06. Function `overlaps` in 04 and 05 | 5 |

- The function `main` of 02 stands in 03 as `split`, with one `ensures` fewer. The two copies already promise different things, and nothing reports it. The author noted by hand that both are the same rule.
- A type for numbers from zero appears under three names in 7 files. `once_each` in 03 and `one_vote_each` in 10 say the same about different fields.
- `Natural` also stands word for word in 07 and 08, which are from other domains. No other function is shared. 01 is in the same domain as 02 and 03 and shares nothing with them.

## What the author could state only as a comment

| Group | Count | Where | Speaks for |
|---|---|---|---|
| The host writes only over the version it read, stores before it acts, stores the returned value, and does promptly what it was told | 10 | 02, 03, 06, 07 twice, 08, 09 three times, 10 | 0.6 |
| Another party answers in time, refuses old tokens, reuses its request number, or keeps asking | 5 | 07, 08 twice, 09, 10 | 0.7 |
| The input is complete and true | 5 | 01, 04, 05, 06, 10 | None. No language can check it |
| Two files hold the same rule | 1 | 03 | 0.5 |

What the author could state and prove without any new form, 07 to 09 over a stored record passed in and returned:

- 07: a repeated request is granted again and stores nothing new. Of two servers that read the same record the later write is lost if the first one committed. The second fact is about `store`, a function of the program that already compares the versions, as the host must.
- 08: once another worker has claimed the job, the old token is `Stale` for ever, for renewing, failing and finishing. The old worker may still claim again under a new token. A finish that was accepted once is accepted again.
- 09: no second booking while an earlier one may have gone through, also after a crash between storing and calling.
- 10: one wrong quote cannot move a live rate out of the range of the other usable quotes. Nothing is stated about the older rate that serves when there are too few quotes.

These hold under the comments above. The language checks the decision, and the host is trusted to keep its part.

## Reproduce

```sh
for f in examples/unseen/*.rule; do for c in check "test --bound 250" prove; do target/release/rulebound ${=c} "$f"; done; done
for f in examples/unseen/wrong/*.rule; do target/release/rulebound test "$f" --bound 250; done
```

The first line is for `zsh`. The default bound was 250 when the study was written and is 500 since, because of the table of wrong versions, see the [decision log](../decisions/README.md).
