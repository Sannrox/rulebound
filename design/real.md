# A real program

A contract of code already in use, written from the code and not the other way round.

## A lease

`examples/real/lease.rule` states what the decision code of a lease library does. The library lets one of several engines write: a successor takes a lease over with a higher token, and a fence refuses older tokens. The contract was written on 2026-12-27 from code already in use, not the other way round.

### What it shows

- **It proves**, with 284 lines of evidence. The first version proved on the first run. A refusal changes nothing, tokens never go back, and once a newer token was given out the old one can never renew or release.
- **It matches the code.** A test in a copy of the library made 6000 random decisions and wrote each as an example. All 6000 pass. They cover every answer, the largest number, and a clock that runs back. The copy and the examples are not kept. A review found that three changes to the contract still proved: an end without a limit, another largest number, and a fence that refuses the current token. Guarantees and examples now exclude them.

### What it found in the library

| Claim | Result |
|---|---|
| A holder that lost the lease can never write | Wrong until the successor's token is admitted. The documents of the library claimed it. See `wrong/lease_stale_write.rule`. |
| A renewal never moves the end earlier | Wrong for a shorter duration or a clock that runs behind. See `wrong/lease_renewal.rule`. |

Both were confirmed by running the library. A duration of more than 584 million years wraps around in the library, so the lease can end far too early. The contract does not model that, since its numbers have no limit.

### What it says about the language

- Holders are numbers in the contract and texts in the library. Only equality matters here.
- `prove` left both wrong claims open. `test` found neither at its default bound, which led to the [third pass](../decisions/generated-inputs.md). It now finds the second.
- The contract stands beside the code. `record_lease.py` lets the contract decide a fixed set of cases around every boundary, and a test of the library replays them. A change of the library that departs from the contract then fails there. After a change of the contract the cases have to be recorded again by hand.
