# One contract for proofs and replay
**The four algorithms now share their guarantees across proof, checked execution, generated tests and counterexample replay.** Changing only the sort contract to demand a nonempty result broke verification. The replay driver independently found the empty input, which correctly returns an empty sequence. This time the mistake was in the requirement.

## What is written once

The contract definitions contain the typed signatures, preconditions, postconditions and predicates. Sorting has two promises.

```
ensures ordered(r)
ensures multiset(r) == multiset(xs)
```

The translator attaches those clauses to the functions extracted from the [case tables](algorithms.md). The runtime adapter compiles each clause as an executable predicate, retaining the preconditions needed for safe evaluation. It builds the checks independently of the program so even an implementation that fails verification can run under observation.

The generator supplies candidate inputs. Compiled preconditions filter them, then the checked entry point validates inputs, executes the case table and checks the result. Replay evaluates a failing example twice. The generator still supplies the finite domains. The independent algorithm tests remain separate because a shared mistake can pass both verification and runtime checks.

## Evidence

| Experiment | Observation |
|---|---|
| Baseline | 7 verification tasks passed. |
| Generated calls | 121 sorts, 105 insertions, 1,641 searches and 1,570 traversals passed. |
| Eight program mutations | All rejected and reproduced. Four violated result clauses. The rest hit a gap, overlap, repeating tail call or invalid index. |
| One contract mutation | Adding `ensures |r| > 0` rejected unchanged sorting in both paths on the empty case. The mutation exists only in a separate process. |
| Different traversal orders | Both still legal. The written guarantee covers reachability and uniqueness. |

## Cost and limits

- **Author.** Four operation-specific replay checks have been removed. Signatures still use the backend notation and the adapter accepts a restricted one-clause-per-line format. No public syntax decision was made.
- **Runtime.** The checked entry point validates the outer call. Recursive interpreter calls remain unchecked at runtime. The proof checks their obligations. Compiled predicates are cached for one standalone process. A build failure stops the run.
- **Graph cost.** Every closed set in the contract contains only valid vertices, so it suffices to quantify over subsets of the vertex domain. This makes the property executable but exponential. The experiment reports a check limit above 10 vertices (1,024 subsets). This cap applies only to checked execution. It does not bound the proof. Other predicate resource failures also prevent a successful check.
- **Trust.** The proof translation, generated predicate compiler and representation conversions remain trusted. The adapter assumes correctly typed inputs and represents Missing as −1. A lack of replayable failures proves nothing.

## Reproduce

From the project directory with the [local backend](proofs.md), run

```sh
cd .tmp/spikes/cases
python3 -B prove.py
python3 -B replay.py
python3 -B controls.py
python3 -B -m unittest discover -p 'check*.py'
```

Keep the shared clauses and independent examples. Defer universal runtime checking. At the December 26 design review, the author can compare the current subset check against a verified reachability calculation. Accept a replacement only if it preserves both directions of the guarantee and catches an unreachable extra vertex. Can the checker choose an efficient evaluation strategy without making authors maintain another specification?

## Reuse decision

- **Job.** Use the same input restrictions and result properties to verify a program, select valid generated inputs, check actual returns and replay failures. Reject invalid inputs, distinguish inconclusive checks and keep builds isolated. No external writes or credentials.
- **Verdict.** Generalize the existing proof specifications into executable predicates using the local backend compiler. Reuse the case interpreter, finite input domains and replay driver. Keep independent algorithm tests as controls. The old replay assertions duplicate the promises and the proof-only definitions cannot run unchanged.
- **Edge.** A disposable local adapter compiles the predicates in a unique temporary directory and translates sequence values and the missing result. No package or service added.
- **Search.** Checked adjacent projects for executable postconditions, contract-driven test generation and runtime assertion checking. Revisited project history and adapter and worker inventory from the prior review. External code, package and issue searches covered precondition filters, postcondition parsing and contract replay.

## Prior art

| Candidate | Take | Adaptation |
|---|---|---|
| Input strategy inference, 0cf0aa16, MIT | Pattern | Filter candidate inputs with the actual preconditions. Count accepted examples so an empty domain cannot silently pass. |
| Condition parser, 1b2f31fc, MIT default | Pattern | Preserve separate preconditions and postconditions with readable failure locations. Use the existing compiler for evaluation. |
| Existing verification backend, 4.11.0, MIT | Depend | Compile only the contracts. Keep the case interpreter independent so it can still execute rejected programs. |

No external implementation copied.
