# Three ways to specify the same operation

**Start with B, exhaustive cases.** In the transfer example, a reviewer can see the outcome and the entire change to the ledger on the same line. Its weakest point is payment recovery. The safety of a retry depends on facts outside the case table.

These are paper designs. Read one column of the [comparison](#comparison) or follow one operation through all three designs. The snippets are contracts only. An implementation may use any algorithm that satisfies them.

## Shared rules

- Amounts are positive integer cents. Balances are nonnegative mathematical integers. A record update copies every unmentioned field. A ledger maps existing IDs to balances. Transfer endpoints must differ.
- An atomic operation observes one state and publishes one transition. Concurrent calls must admit a serial order respecting completed calls. A rejected operation leaves state unchanged. No fairness or eventual completion follows from these rules.
- Each payment ID owns a durable entry. Admission atomically binds the ID to its amount before any send. An identical request reuses the entry. A conflicting amount is rejected. We compare the recovery step after admission, including the first attempt.
- A payment entry is either `Pending` or `Paid(receipt)`. The worker observes a verified matching receipt, permission to retry safely, or uncertainty. A receipt takes precedence. A stored receipt always wins. The step can request a send, never declare that a send succeeded. Success is returned only after the receipt is durable.

**External assumption.** A safe send uses the original ID and amount. The service must enforce at most one charge for that ID across concurrent and delayed deliveries, including rejecting stale sends after its guarantee expires. A local time check cannot enforce this. If those conditions cannot be established, the observation is uncertain. Reconciliation can later supply a verified receipt. This deliberately sacrifices automatic progress when safety is unknown.

## 1. [Withdraw](../examples/withdraw.md)

Can a successful withdrawal from account 42 return account 99?

### A · Logical clauses

Each clause rules out outcomes. All must hold. Anything left unconstrained can vary.

```
fn withdraw(a, n) -> result
  ensures n >  a.balance implies result == Insufficient
  ensures n <= a.balance implies result == Ok(a with balance = a.balance - n)
```

Equality with a copied account protects the ID. Replacing the second equality with a check on balance alone loses that protection.

### B · Exhaustive cases

Exactly one row must match each valid input. The right side gives the complete result. Overlap and missing cases are errors.

```
fn withdraw(a, n)
  when n >  a.balance => Insufficient
  when n <= a.balance => Ok(a with balance = a.balance - n)
```

### C · Executable reference

A pure reference function computes the expected observation. The implementation must agree with it. Branches are ordered.

```
model withdraw(a, n)
  if n > a.balance
    return Insufficient
  return Ok(a with balance = a.balance - n)
```

**Reading check.** All three preserve identity and accept withdrawing the entire balance. The record update does most of the work. Changing the comparison to reject exact withdrawals can produce a perfectly deterministic mistake.

## 2. [Transfer](../examples/transfer.md)

Can two withdrawals of 80 from a balance of 100 both succeed?

### A · Logical clauses

`L` is the ledger at the operation's serial position. `next` is its entire successor.

```
atomic transfer(L, from, to, n) -> result
  requires from != to
  ensures L[from] < n implies result == Insufficient and next == L
  ensures L[from] >= n implies result == Ok and
    next == L with [from] = L[from] - n, [to] = L[to] + n
```

### B · Exhaustive cases

Only listed locations change. Updates use the same starting state. A row without changes preserves everything.

```
atomic transfer(L, from, to, n)
  requires from != to
  when L[from] <  n => Insufficient
  when L[from] >= n => Ok changing L[from] -= n, L[to] += n
```

### C · Executable reference

Each return supplies both the result and the entire next state.

```
atomic model transfer(L, from, to, n)
  requires from != to
  if L[from] < n
    return (Insufficient, L)
  return (Ok, L with [from] = L[from] - n, [to] = L[to] + n)
```

**Reading check.** Whichever transfer goes first leaves 20. The next one must fail. All three leave the winner open. None establishes that an actual storage adapter provides the required isolation. Removing the serial ordering rule breaks the argument in every design.

## 3. [Process payment](../examples/process_payment.md)

After a crash, can a worker send a second request? Can the service charge twice?

### A · Logical clauses

`p` is the status for the immutable payment request `q`. The output is a single decision, so a return cannot also request a send.

```
atomic resume(q, p, observation) -> decision
  ensures p == Paid(r) implies (decision, next) == (Return(r), p)
  ensures p == Pending and observation == Confirmed(r)
    implies (decision, next) == (Return(r), Paid(r))
  ensures p == Pending and observation == Safe
    implies (decision, next) == (Send(q), p)
  ensures p == Pending and observation == Unknown
    implies (decision, next) == (Reconcile, p)
```

Here a pattern variable such as `r` binds the receipt in its clause. Adding a fourth observation without updating the contract can leave a pending decision unconstrained.

### B · Exhaustive cases

```
atomic resume(q, p, observation)
  match p, observation
    Paid(r), _            => Return(r)
    Pending, Confirmed(r) => Return(r) changing p = Paid(r)
    Pending, Safe         => Send(q)
    Pending, Unknown      => Reconcile
```

The wildcard is intentional. Once paid, even a stale retry permission cannot authorize another send. Adding a new observation forces a decision for pending payments.

### C · Executable reference

```
atomic model resume(q, p, observation)
  if p is Paid(r)
    return (Return(r), p)
  match observation
    Confirmed(r) => return (Return(r), Paid(r))
    Safe         => return (Send(q), p)
    Unknown      => return (Reconcile, p)
```

**Reading check.** All three can issue the same request twice while pending. They cannot establish a single external charge from local state. After a successful charge and a crash, an unknown outcome leads to reconciliation. A later confirmation records the receipt. A subsequent call returns that receipt regardless of its observation.

## Comparison

| Review question | A · Clauses | B · Cases | C · Reference |
|---|---|---|---|
| What does the author write? | Constraints on all allowable outcomes | One complete outcome per input case | A second, pure computation |
| What does the reader reconstruct? | Intersection of every applicable clause | Matching row and unchanged state rule | Execution path and returned state |
| How can a branch disappear? | Missing implication leaves a hole | Coverage must be established | A broad earlier return can hide a later path |
| How many times is an unchanged ledger or payment status written out? | 4 | 0 | 4 |
| What is easiest to express? | A property without choosing an algorithm or unique answer | A small set of state changes | A calculation with intermediate values |
| What cost moves to tooling? | Satisfiability, coverage and conflicting clauses | Disjointness and coverage of guards | Termination and equivalence to the model |

The count includes one rejected transfer and three payment decisions that preserve status. It excludes shared assumptions. It measures repetition only. No human reading times have been collected.

### Where B loses

Suppose a search over [7, 7] may return either matching index. A can say that the result must point to a 7. B and C as written force the author to pick an index or extend the language. This is different from the transfer race, where the order varies but each individual step has one result. If intentionally open results are common, prefer A over adding a second contract system.

### Decision

1. **Try B on paper first.** Keep record updates and unchanged state by default. Use simple comparisons and variant matches. If coverage cannot be established, report it as unresolved. A timeout cannot certify completeness.
2. **Defer combining the designs.** Supporting all three would require readers to learn three ways to interpret a missing case. The cost of B is that the author must classify every input and the reviewer must know the default for state.
3. **Keep the external assumption visible.** A reader who concludes that the case table guarantees a single charge has missed the most important part of the payment contract.

## Reading experiment

Use [copy 1](reading/1.md), [copy 2](reading/2.md) or [copy 3](reading/3.md). Each includes a short notation guide.

The design author can give each reader one version of each operation, with the shared rules and without commentary. Rotate ABC, BCA and CAB across readers so nobody sees the same problem twice. Ask each reader to mark the clause or assumption that settles these questions.

| Prompt | Expected answer |
|---|---|
| Withdraw exactly 100 from account 42 holding 100. What fields can differ? | Only balance, now zero. |
| Two transfers compete for 100. Which final balances are legal? | (20, 80, 0) and (20, 0, 80). |
| A charge succeeded, the worker crashed and the guarantee expired. What happens without a receipt? | Remain pending and reconcile. No blind resend. |
| What prevents two charges when two workers both receive permission? | The service's enforcement across deliveries. |

Record errors, time to answer and every unstated assumption readers supply. At the planned December 26 review, reject any apparent speedup that increases harmful mistakes. If B saves no time or readers miss the preservation rule, revisit A. Without reader data the preference remains provisional. Test the effect of showing counterexamples separately.

## Reuse decision

- **Job.** Given a proposed operation, express allowed outcomes and compare what a reviewer must infer before accepting a change. Preserve identity, ordering, recoverability and explicit uncertainty.
- **Verdict.** Reuse the three reading tests and the prior review's outcomes. The proposal supplies clauses and record updates. The critique supplies comparison questions. Neither requires a runtime for this exercise.
- **Edge.** Cases and reference functions are competing paper notations. The ledger, receipt validation, durable admission and service guarantees belong to the examples.
- **Search.** Rechecked the guide, design notes and examples for postconditions, reference models, frame conditions and guarded transitions. Nearby matches covered application-specific state checks or unrelated model execution. No project history, adapters, background jobs or shared dependencies are available here.

## Additional prior art

The [earlier review](prior-art.md) covers relational specifications, mutation and behavior comparison. Additional code, package and issue searches covered guarded commit actions, stateful reference models and unchanged state.

| Source locator | Take | What carries over | Limit |
|---|---|---|---|
| Transaction commit example, revision 59fd4c8a, TCommit.tla, MIT | Pattern | Guard changes and preserve untouched entries. Check consistency across participants. | A possible transition need not make progress. Disjoint cases deliberately narrow the permitted choices. |
| Stateful testing engine, revision 446ed4f0, stateful.py, MPL 2.0 | Pattern | Check invariants initially and after steps. Only run applicable checks. | Generated runs sample histories. An unreachable guard can hide the intended case. |

No code was copied. The unresolved question is whether readers can spot an unsafe external assumption as quickly as an incorrect balance.
