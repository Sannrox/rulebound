# Rulebound

**Humans understand the guarantees. AI implements. The compiler independently verifies.**

Rulebound is a small contract language for writing down what a decision in your code promises, and checking that it keeps the promise. You write the rules and a few examples. The tool looks for an input that breaks them, and can prove that none exists.

It is not for blockchain contracts. It is for decisions such as who holds a lease, whether a plan has enough approvals, or whether a change may start now.

> **Experimental.** This is a research project with no support promise. The language and the tool may change without notice. Every change is tested on Linux and macOS, not on Windows. Use it for decisions that are reviewed anyway.

## A claim that turned out wrong

One of several servers holds a lease and may write. It renews the lease to keep it. It sounds safe to say that a renewal never makes the lease end earlier:

```rule from examples/real/wrong/lease_renewal.rule
fn never_shortened(s: Slot, h: Int, t: Int, ttl: Natural, now: Natural) -> Bool
  requires sound(s)
  ensures result
  when true => main(s, Renew(h, t, ttl), now).answer is Granted(_, _) implies ends(main(s, Renew(h, t, ttl), now).slot.hold) >= ends(s.hold)
```

`rulebound test examples/real/wrong/lease_renewal.rule` finds a case where it does:

```text from test examples/real/wrong/lease_renewal.rule
counterexample: cases never_shortened: 688 tried, 476 admitted. failure replayed at line 172 [post]: never_shortened(Slot { last_token = 1, hold = Held(0, 1, 1) }, 0, 1, 0, 0): ensures clause 1 failed for result false: `result`
```

The lease ends at 1. Renewing it at time 0 for a duration of 0 moves the end to 0. The library this contract was written from did the same.

What does hold is in [`examples/real/lease.rule`](examples/real/lease.rule), and it is proved for every input: tokens never go back, and once a newer token was given out, the old holder can never renew or release. See [how it was written and checked](design/real.md), and [two larger rules](examples/rules/README.md) about approvals and time windows.

## A whole program

```rule from examples/withdrawal.rule
type Cents = Int where self >= 0
type Amount = Int where self > 0
type Account = { id: Int, balance: Cents }
type Outcome = Ok(Account) | Insufficient

fn main(a: Account, n: Amount) -> Outcome
  ensures (result == Insufficient) == (n > a.balance)
  ensures n <= a.balance implies result == Ok(a with balance = a.balance - n)
  when n > a.balance => Insufficient
  when n <= a.balance => Ok(a with balance = a.balance - n)

example main(Account { id = 42, balance = 100 }, 100) == Ok(Account { id = 42, balance = 0 })
example main(Account { id = 42, balance = 100 }, 101) == Insufficient
```

The `ensures` lines are the promise. The `when` lines are the implementation. Exactly one of them must apply to every input.

## Try it

You need a recent stable Rust. The crate has no dependencies.

```
cargo build --release
target/release/rulebound check examples/sort.rule
target/release/rulebound run examples/sort.rule '[3, 1, 2]'
target/release/rulebound test examples/sort.rule
target/release/rulebound prove examples/sort.rule
```

| Command | What it does | What a pass means |
|---|---|---|
| `check` | Checks types and runs the examples | The examples hold |
| `run` | Evaluates `main` on your input | The contract held on this input |
| `test` | Tries generated inputs | No fault found among the inputs tried. Not a proof |
| `prove` | Translates the program and hands it to a verifier | The guarantees hold for every valid input |

`prove` needs [Dafny](https://github.com/dafny-lang/dafny) 4.11.0, the only version tested. This downloads it into `target/`, checks it and puts it on the search path of your shell:

```
export PATH="$(scripts/install-dafny):$PATH"
```

Or install [the release](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) yourself and put `dafny` on your `PATH`, or its location in the `BACKEND` environment variable. The other commands work without it.

Exit codes are 0 for a pass, 1 for a fault, 2 for wrong usage and 3 for unresolved. `--json` prints the result as one object.

## Write your own

The [guide](GUIDE.md) is one page: the whole language, the usual mistakes, and what to do when a proof stays open. To have a coding agent write a contract, paste this:

```text
Read GUIDE.md in this repository. Then write a Rulebound contract for the decision I describe, and follow the loop in the guide until check, test and prove pass. Show me the guarantees first, and tell me about anything that stays unresolved.
```

## What it does not do

- **It does not check your real code.** It checks the contract. To tie the two together, test your code against the contract's answers.
- **It performs no effects.** A program decides. Reading, storing and calling others is up to the code around it, which has [duties of its own](design/host.md).
- **A proof says only what the guarantees say.** A weak guarantee proves and tells you little.
- **It can fail to decide.** An unproved obligation is reported as unresolved, never as a pass. Two of the 17 original programs are still unproved.
- **You trust** the translator, Dafny, and the reviewed proof files in `proofs/`, which are built into the tool.
- **No imports, type parameters or mutual recursion.** Each program is one file.

## Tests

```
scripts/check
```

This runs format, lint and all tests. The tests of `prove` need Dafny. `git config core.hooksPath .githooks` runs it on every commit. GitHub runs it on Linux and macOS for every change. After a change to a workflow, run `scripts/check-workflows`.

## Read more

- [Guide](GUIDE.md): how to write a contract
- [Language draft](design/specification.md): the grammar and its meaning
- [Command line](design/runner.md): output, limits and exit codes
- [Readiness review](design/readiness.md): what was tested and what is missing
- [Design notes](design/README.md) and [decisions](decisions/README.md): how it came to be this way
- [Status](STATUS.md) and [roadmap](ROADMAP.md)

## Issues

Bug reports and ideas are welcome as issues. Outside pull requests are not taken for now. The most valuable report is a program that `prove` accepts although an input breaks it. Report security problems privately through the Security tab.

## License

[Apache-2.0](LICENSE)
