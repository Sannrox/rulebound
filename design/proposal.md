I would design it around one rule: **a reviewer who reads only a function's signature and contract knows everything it can do and everything it guarantees, and the machine checks the body.**

## What it looks like

```
type Cents = int where self >= 0

type Account = {
    id:      AccountId
    balance: Cents
}

fn withdraw(acct: Account, amount: Cents) Result<Account, InsufficientFunds>
    requires amount > 0
    ensures  ok(next) => next.balance == acct.balance - amount
    ensures  err(_)   => amount > acct.balance
    example  withdraw({id: 1, balance: 100}, 30)  == ok({id: 1, balance: 70})
    example  withdraw({id: 1, balance: 100}, 130) == err(InsufficientFunds)
{
    if amount > acct.balance {
        return err(InsufficientFunds)
    }
    return ok({ ...acct, balance: acct.balance - amount })
}

// Can touch the database and the clock, and nothing else.
fn pay(db: Db, clock: Clock, req: Payment) Result<Receipt, PayError> proved

fn main(sys: System) {
    db := sys.open_db("payments")
    serve(sys.net.listen(8080), db, sys.clock)
}
```

## The decisions

| Area        | Choice                                                                    | Why                                                                                                   |
| ----------- | ------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------- |
| Memory      | Garbage collected, immutable values, no null                              | No lifetimes to read, and proofs become mostly automatic                                              |
| Mutation    | `mut` parameters only, exclusive, marked at the call site                 | The single-writer rule without annotations                                                            |
| Effects     | Capabilities passed from `main`, no globals                               | The signature shows the blast radius                                                                  |
| Types       | Structs, sum types, exhaustive `match`, refinements (`where`)             | Refinements give most of the proof power in a form people can read                                    |
| Contracts   | `requires`/`ensures` in the same syntax as code                           | No second language to learn                                                                           |
| Examples    | Part of the contract, checked against both contract and body              | Concrete cases are the spec form non-experts read best                                                |
| Assurance   | Every function is `proved`, `checked` (at runtime), or `trusted`          | The compiler prints the full list of what is trusted; that list plus the contracts is what you review |
| Concurrency | Tasks exchange immutable or moved values                                  | No data races by construction                                                                         |
| Surface     | No macros, overloading, implicit conversions or exceptions; one formatter | What you read is all that happens                                                                     |

Two features target the unsolved spec-reading problem:

- **Weak-contract detection.** The tool searches for a wrong implementation that still satisfies your contract and shows it to you. If `sort` only promises a sorted result, it reports that returning an empty list passes.
- **Simulation built in.** Because all IO comes through capabilities, tests can swap in a simulated clock, network and disk, then replay crashes and restarts deterministically.

## What I would leave out
- **My own prover and backend.** Contracts translate to an existing solver, and code compiles to Go or Rust source.
- **Systems-level control.** There is no manual memory management and no `unsafe`; foreign calls are `trusted` and show up in the list.
- **Version one extras.** No traits with complex bounds, no async function colouring, and no package registry.

## Build order
1. Write the paper spec and example programs, then run the reading test from before.
2. Build the parser, type checker and an interpreter that checks contracts at runtime. This is already useful, since contracts can drive generated tests.
3. Translate contracts to a solver, which lets functions move from `checked` to `proved`.
4. Compile to Go or Rust source.
5. Add the simulation capabilities.

## Risks
- **Solver instability.** Automatic proofs can time out or break after unrelated edits. This is the known weak point of the approach.
- **Contracts for effectful code.** Stating what `pay` guarantees needs a model of the database, which is harder than the pure `withdraw` case.
- **The translation is trusted.** A bug in the step from your language to the solver undermines every proof.