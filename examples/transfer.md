# Transfer

A starts with 100 cents. B and C each start with zero. Two requests arrive together, each transferring 80 cents from A, one to B and one to C.

## Proposed guarantees

Each successful request atomically writes the source balance it read minus 80 and the destination balance it read plus 80. No balance becomes negative.

<details>
<summary>Can both requests succeed?</summary>

Both requests could read 100 from A and each write back 20. B and C each receive 80. The final total is 180 cents.

Require the observable result to match a serial execution that checks funds at the time of each transfer. With no other activity, one transfer succeeds and the other fails for insufficient funds. Either recipient can win. The total stays at 100.

</details>
