# Seat reservation benchmark · Draft 0.1

This benchmark exercises the 0.1 surface on a realistic ticketing step. One invocation decides one seat. It is a proposal for review. The 13 examples live in examples/seat.rule and pass under the local checker. This is not a formal proof.

## Scope

Each invocation takes the current seat, one command and a clock reading, and returns the successor seat. A refusal returns the seat unchanged. A hold lasts a fixed 300 seconds, starting inclusive and expiring exclusive. A hold made at time 100 is live through 399 and dead at 400. A sold seat is terminal.

Hold succeeds only on a free seat or an expired hold, including at the exact expiry reading. A duplicate Hold on a live seat never extends it, even from the same buyer with the same token. Confirm and Release succeed only on a live hold whose buyer and token both match.

## Host contract

The language cannot see history, so the host owns these facts and the program assumes them.

- The host authenticates the buyer id before it builds a command.
- The host supplies a fresh token for every new Hold request. A token is never reused on a seat, even by the same buyer, and a refused Hold still burns its token.
- The host durably deduplicates every request id together with its payload and outcome, including after the hold has expired. A request's immutable identity is its id, the seat and the authenticated buyer. A retry with the same id and a different seat, buyer or payload is rejected. A retry with the same payload replays the committed outcome, never the payload or the current seat details, and never mints a second token. A request that is pending but not committed is reported as pending, distinct from a committed outcome. Replies never expose another buyer's token.
- The host commits with compare and set on the seat version and writes the request outcome in the same atomic step.

## Time at commit

The caller never chooses `now`. The host reads it from the authoritative store clock that orders commits, which never moves backward across commits. The reading is taken inside the same atomic step that checks the seat version and writes the outcome, and every command is evaluated at that reading, refusals included. A hold lasts exactly 300 seconds. There is no skew allowance and no fallback to a caller or local clock. If the host cannot take such a reading, it does not evaluate.

## Program

```
type Seat = Free | Held(Int, Int, Int) | Sold(Int, Int)
type Command = Hold(Int, Int) | Confirm(Int, Int) | Release(Int, Int)

// Seat holds buyer, token, deadline. Sold holds buyer, token.
// Hold, Confirm and Release carry buyer then token.
fn main(seat: Seat, cmd: Command, now: Int) -> Seat
  requires now >= 0
  ensures (not sold(seat) and sold(result)) implies sells(seat, cmd, now, result)
  ensures sold(seat) implies result == seat
  ensures live(seat, now) implies (result == seat or by_holder(seat, cmd, now))
  match seat, cmd
    Free, Hold(b, t) => Held(b, t, now + 300)
    Free, Confirm(_, _) => seat
    Free, Release(_, _) => seat
    Held(_, _, d), Hold(b, t) => pick(now < d, seat, Held(b, t, now + 300))
    Held(hb, ht, d), Confirm(b, t) => pick(holds(hb, ht, d, b, t, now), Sold(b, t), seat)
    Held(hb, ht, d), Release(b, t) => pick(holds(hb, ht, d, b, t, now), Free, seat)
    Sold(_, _), _ => seat

// Chooses between two seats. Both arms are already built and pure.
fn pick(ok: Bool, grant: Seat, refuse: Seat) -> Seat
  when ok => grant
  when not ok => refuse

// A hold is live before its deadline and owned by exactly this buyer and token.
fn holds(hb: Int, ht: Int, d: Int, b: Int, t: Int, now: Int) -> Bool
  when true => now < d and hb == b and ht == t

fn held_by(seat: Seat, b: Int, t: Int, now: Int) -> Bool
  match seat
    Free => false
    Held(hb, ht, d) => holds(hb, ht, d, b, t, now)
    Sold(_, _) => false

fn live(seat: Seat, now: Int) -> Bool
  match seat
    Free => false
    Held(_, _, d) => now < d
    Sold(_, _) => false

fn sold(seat: Seat) -> Bool
  match seat
    Free => false
    Held(_, _, _) => false
    Sold(_, _) => true

// A sale needs a matching live Confirm and the result must be exactly Sold(b, t).
fn sells(seat: Seat, cmd: Command, now: Int, nextSeat: Seat) -> Bool
  match cmd
    Hold(_, _) => false
    Confirm(b, t) => held_by(seat, b, t, now) and nextSeat == Sold(b, t)
    Release(_, _) => false

fn by_holder(seat: Seat, cmd: Command, now: Int) -> Bool
  match cmd
    Hold(_, _) => false
    Confirm(b, t) => held_by(seat, b, t, now)
    Release(b, t) => held_by(seat, b, t, now)

example main(Free, Hold(7, 1), 100) == Held(7, 1, 400)
example main(Held(7, 1, 400), Hold(8, 2), 399) == Held(7, 1, 400)
example main(Held(7, 1, 400), Hold(8, 2), 400) == Held(8, 2, 700)
example main(Held(7, 1, 400), Hold(7, 1), 250) == Held(7, 1, 400)
example main(Held(7, 1, 400), Confirm(7, 1), 399) == Sold(7, 1)
example main(Held(7, 1, 400), Confirm(7, 1), 400) == Held(7, 1, 400)
example main(Held(7, 2, 700), Confirm(7, 1), 450) == Held(7, 2, 700)
example main(Held(7, 1, 400), Confirm(8, 1), 100) == Held(7, 1, 400)
example main(Held(7, 1, 400), Release(7, 1), 100) == Free
example main(Held(7, 1, 400), Release(8, 1), 100) == Held(7, 1, 400)
example main(Free, Confirm(7, 1), 0) == Free
example main(Sold(7, 1), Hold(8, 2), 9999) == Sold(7, 1)
example main(Sold(7, 1), Release(7, 1), 500) == Sold(7, 1)
```

The three guarantees overlap: a Confirm that sells a live hold is constrained by both the first and the third. The first limits how a sale can arise. The second makes a sale final. The third lets only the matching holder change a live hold, which also rules out extension by a duplicate Hold. They still under-specify grants. A program that always returns `seat` satisfies all three, so the examples carry the grant behavior.

## Traces

### Stale same-buyer confirmation

1. At time 100, request r1 Hold(7, 1) meets Free and yields Held(7, 1, 400).
2. Buyer 7 does not confirm. At exactly 400, request r2 Hold(7, 2) carries a fresh token and yields Held(7, 2, 700).
3. A delayed r3 Confirm(7, 1) arrives at 450. The buyer matches but token 1 differs from token 2, so the seat is unchanged and the host stores the refusal.
4. Confirm(7, 2) at 450 yields Sold(7, 2).

Without the token check, step 3 would sell on an authorization that expired at 400.

### Competing compare and set retry after a crash

1. The seat is Free at version 5 and the clock is near 1000. Workers A and B both read version 5. The host has stored r10 as Hold(7, 11) and r11 as Hold(8, 12), both pending with no outcome.
2. A's atomic step reads 1000, yields Held(7, 11, 1300), commits version 6 together with the r10 outcome, and crashes before acknowledging. r10 is now committed.
3. B's provisional reading of 1001 counts only if its commit succeeds. B tries to commit from version 5, the write fails, nothing is applied, and 1001 is discarded. B re-reads version 6, takes a fresh reading of 1002 inside its next atomic step, evaluates again, and gets the seat unchanged because the hold is live. The host stores the refusal for r11 and token 12 stays burned.
4. Another worker retries r10. Deduplication finds it committed and replays the stored outcome Held(7, 11, 1300) without evaluating or reading the clock.

Had A crashed before its write, r10 would still be pending, and a retry would be reported as pending until a worker commits it. That worker would evaluate the stored Hold(7, 11) at a fresh reading against the current version. It could then be refused, and it would never receive a second token.

## Expressiveness costs

- There is no `if`, so every branch becomes a `when` helper. `pick` exists only to choose between two seats, and both arms are built eagerly.
- Guards cannot destructure. Reading a payload needs a `match`, so `holds`, `held_by`, `live` and `sold` exist largely so that `ensures` can talk about variants.
- Wildcards cannot overlap other rows, so only the terminal Sold seat collapses to one row, and the Free and Held cases spell out every command.
- A returned seat carries no refusal reason. The host learns of a refusal only by comparing the result with the input, and it cannot tell a wrong buyer, a stale token and an expiry apart.
- Contracts are single step and pure. Token freshness, deduplication, version fencing and clock authority cannot be stated. Stale confirmation safety rests on the host contract, and a reused token from the same buyer would let an old Confirm sell without any check in the program noticing.

## Recommendation

The smallest decision is to change nothing in 0.1. Keep the helpers, keep the Seat return, and record the four host facts above as the stated assumptions of this benchmark. The host edge must then show crash, restart and takeover behavior for deduplication and version fencing. Defer pattern guards and a refusal variant until a second program pays for them.

## Reuse decision

This work generalizes the pure transfer snapshot and the payment retry examples. The program keeps their snapshot in, snapshot out shape and leaves request identity and commit to the host edge. Searches of adjacent trees for seat hold, reservation expiry, ticket reservation and reserved_until found no reusable evaluator and no history or adapters, so nothing is adapted. Prior art is taken as a pattern only, namely the availability rechecks in cart.py and orders.py at AGPL3 revision d0e8dd1d, which informed rechecking at commit. No code was copied.
