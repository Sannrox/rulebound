## Reuse decision
- **Job:** Plan proof task P1. Prove the lift stop, caret version pick and shift roster programs with checked induction facts, without changing the compiler.
- **Verdict:** Reuse
- **Concept:** The trusted linted companion format. Three independent `.dfy` files in the private proofs directory, one per named program. Hints bind by function name through `function`, `ensures`, `decreases` and `call` directives. No new syntax and no new contract.
- **Edge:** Induction facts live only in companions. Lint stays fail closed. Emitted code must appear unchanged in the verified source. Evidence stays checked or unresolved, never assumed.
- **Searched:** Local `reachability.dfy`, local peer `.dfy` files and the proof verifier adapters. Online searches for sequence lemma and append induction patterns.

## Prior art take

| Source | License | Take | Decision |
|---|---|---|---|
| Local `reachability.dfy` | Local | Closed set induction with a lemma called by name | Same shape, new files |
| Standard collection sequence file, induction on concat | MIT | Idea of splitting at the head and inducting on the tail | Reimplement, copy nothing |
| Closed graph tutorial | Not relied on | Pattern only | No copies |

## Proof targets (done 2026-12-20)
- **Lift:** `nearest.dfy` gives `nearest` one step lemma. Two list inductions show that a list with nothing ahead has no closer call, and that `no_closer` carries over to a floor that is not farther. The planned lemma for the flipped direction was not needed, since `main` proves without a hint.
- **Versions:** `best.dfy` gives `best` one step lemma over any valid choice for the tail. It rests on `below` being strict and transitive, a head step for `none_allowed` and an order step for `none_newer`.
- **Roster:** `roster.dfy` gives `find` one step lemma that establishes the preconditions of both recursive calls. Step lemmas extend `quiet` by one column, carry it to the end of a row and extend `calm_rows` by one row. No lemma relating `pairs_ok` to `rested` was needed.

## Complexity ledger

| Item | Decision |
|---|---|
| New hint syntax | Cut |
| Compiler changes | Cut |
| Axioms or assumed facts | Cut |
| One shared companion | Cut, files stay independent |
| Mutant test | Kept, one focused test |

## Acceptance gates
1. Each companion passes lint and each program proves on its own.
2. Dropping any one companion leaves only its program unresolved.
3. One separate test runs 5 executable mutants, one per open obligation. A pick behind the car targets `nearest` ensures 2, a farthest pick targets `nearest` ensures 3, an oldest pick targets `best` ensures 1, a skipped row targets the `find` recursive call requires 2 and a one sided gap check targets the `find` recursive call requires 3. Each input is explicit. The planned early reversal broke `main` ensures 2 and the planned wrong zero major bound changed a helper used on both sides of the contract, so both were replaced.
4. Each mutated source strips its examples. It must still pass `check`, a direct `run` must fail naming the intended clause, and `prove` must prove nothing while the companion is attached. `test` results are recorded in the plan entry, since generation misses the oldest pick.
5. The test passes source on stdin and writes no files.

The companions moved from `rulebound/proofs/` to `proofs/` at the project root when the host port was accepted.

## Known limits

- **Attachment is by name.** A companion applies to any program that defines all the functions it names. A copy that changes one signature is refused as stale, and a copy with a different contract can be left unresolved though it would prove alone. Both fail closed. This will affect comparison copies of these three programs under `examples/variants/` and needs an owner decision before such a copy is written.
- **Blame lands on the companion.** When a wrong variant breaks a step lemma, `prove` reports the companion declarations at the hinted function, not the user clause.
