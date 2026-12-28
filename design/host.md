# The host's part

A program decides. It reads nothing, stores nothing and calls nobody. The host does all three, and the guarantees of a program about retries, races and crashes hold only if the host keeps these duties. The programs named here are under `examples/unseen/`.

| Duty | Without it |
|---|---|
| **Compare and write in one step.** Replace a record only if it is still the one the decision read: the same version, or the same record where it holds none, as in 09. After a conflict read again and decide again. | A blind write removes a discount another server already promised (07), hands one token to two workers (08), or pays for a second label (09) |
| **Store before you act.** Answer a customer or call an outside party only after the returned record is stored for good. | A promise is not kept (07), or a crash after the call leads to a second paid booking (09) |
| **Act once per stored decision, and promptly.** Send the request the decision asked for, soon after the time it recorded. | A delayed request arrives after the program has ruled it out (09) |
| **Repeat a request under its old number.** A caller that heard no answer asks again with the same request number or token. | The repeat counts as a new request (07, 08) |
| **Pass the token on.** The party that takes the effect refuses a token lower than the highest it has seen. | A stalled worker overwrites the work of its successor (08) |
| **Send only what may be replaced.** Until a job is finished, a successor sends the effect again under a higher token, and the receiver takes it in place of the first. | An effect that cannot be replaced happens twice (08) |
| **Turn silence into an input.** A party that does not answer in time becomes a value such as `Nothing` or `TimedOut`. | The program never gets to decide (09, 10) |

An author writes a program for such a host like this:

- The stored record holds a version, and each change raises it by one. A small record can go without, if the host compares all of it.
- The input that can repeat carries its number, and the decision for a known number changes nothing.
- An attempt is part of the record before it is made, with its time.
- Every effect the host must perform is a variant or a field of what `main` returns, in a type apart from the answers for the caller. In the [reading test](../decisions/sketches/effects/README.md) readers missed effects named only in a comment, and one that stood in a type called `Answer`. The copies of 08 and 10 under `examples/unseen/variants/` keep this rule.
- A guarantee of `main` says when each effect is due, when it is not, and with which values, without calling the function that computes it. A clause such as `result.keep == to_keep(result.decision, now)` compares the code with itself and proves whatever the code does.
- The stored record shows an effect that is still open, and a restart asks for it again. A host can crash after it stored and before it acted. If the repeat is only told that its number is known, the effect is lost. Program 09 keeps the attempt open until news settles it, and in 08 the claim runs out and is taken again. All three [held-out programs](../decisions/sketches/effects/heldout/key.md) of the reading test get this wrong and prove. The pharmacy one records that a pack was handed out, and nothing asks for it again.
- Storing the returned record is the host's part in every program and needs no variant of its own. An effect and an answer may stand side by side in one result, as long as their types differ.
- Retry, race and stale writer rules are stated as functions with `ensures result`, as `retry_is_granted`, `race_is_safe` and `old_worker_is_fenced` do.

## Evidence

`tests/host.rs` runs 07, 08 and 09 through the built binary under a simulated host. It visits every order of its steps, for three servers and one coupon, for two workers who claim, renew, give up and finish one job, and for clerks with a carrier that refuses, stays silent or loses its answer. A worker or clerk can stall between any two steps. In 07 a server decides and stores in one step, since its decision reads no clock. Up to two crashes fall anywhere, except in the run with two clerks, which has none and stops once a fourth attempt is stored. The same run with one crash and all attempts was done once on 2026-12-27, over 465056 states, and broke nothing.

| Host | Coupon | Export | Label |
|---|---|---|---|
| Keeps every duty | No guarantee breaks | No guarantee breaks | No guarantee breaks |
| Writes without comparing | A promised discount is lost | Two workers hold one token | Two clerks pay for a label each |
| Acts before it stores | A promise is not kept | Not run | A second label is paid for |
| Receiver takes any token | Does not apply | A stalled worker exports last | Does not apply |

What this does not show:

- The store, the clock and the outside parties are simulated. No real store was tested.
- The limits are small. The proofs in the programs cover records of any size, and the simulation covers the steps between them.
- The simulation checks what a host can see: one finish a job, no export after it, a true answer to a finish, one worker a token. What a single decision may answer, such as that a live claim is not taken away or that an old token cannot give up the claim of its successor, is proved in the programs and not checked again here.
- With one clerk no refusal of the carrier arrives late. With two it can, since a clerk may stall on the news.
- The simulation finds a mistake in 09 that its own contract allows. If any refusal cleared every attempt, the program would still pass `check`, `test` and `prove`, and two clerks would pay twice. The contract speaks of what the program has learned and does not say what it may learn.
- Prompt sending, repeating under the old number and turning silence into an input are kept in every run. No run leaves them out.
- That something happens in the end is not checked. A host that never asks again breaks no guarantee here.
