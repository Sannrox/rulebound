# Design notes

The question behind the language: can a reviewer spot a dangerous implementation by reading only its signature, contract and examples?

Notes from early experiments mention scripts that were not kept. They record what was found and cannot be rerun.

## Reading test

Read each scenario and its proposed guarantees. Try to find a harmful outcome they still allow before opening the counterexample.

1. [Withdraw](../examples/withdraw.md) tests whether the contract protects account identity.
2. [Transfer](../examples/transfer.md) tests whether concurrent operations preserve money.
3. [Process payment](../examples/process_payment.md) tests recovery after an uncertain charge.

The [prior-art review](prior-art.md) walks through the outcomes. Read it after trying the scenarios.

## The language today

- [Language draft](specification.md) and [six example programs](programs.md)
- [Command line](runner.md) and [editor setup](editor.md)
- [Duties of the host](host.md)
- [Proof hints and companions](verification-usability.md)
- [Draft of the 1.0 promise](compatibility.md) and [readiness review](readiness.md)

## Evidence

- [A contract of code in use](real.md) and [two larger rules](../examples/rules/README.md)
- [Ten unseen programs](unseen.md), [ten unfamiliar ones](unfamiliar.md) and the [stress report](stress.md)
- [Seat reservation](seat-reservation.md), a benchmark and what it cannot state

## How it came about

- [Original proposal](proposal.md), [critique](critique.md) and [scope](scope.md)
- [Three contract designs compared](language-designs.md)
- [Can the case table be the program?](executable-cases.md)
- [Recursive cases and algorithms](algorithms.md)
- [Proof experiment](proofs.md), [automatic hints and replay](automation.md) and [one contract for both](shared-contracts.md)
- [First implementation](implementation.md)
