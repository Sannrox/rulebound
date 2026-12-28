# What can a reviewer infer?

A proof can establish every stated guarantee while leaving a critical field unconstrained. The first design question is how to help a reviewer notice the omission.

## Show permitted behavior

For each contract, try to produce two observably different results for the same input. Show the difference and the clause that would rule it out. Some choices are intentionally open. A reviewer decides which differences matter. A search that finds nothing gives no general proof of completeness.

## Make assurance specific

Track which guarantees have proofs, which get checked at runtime and which depend on trusted assumptions. A runtime check that detects a duplicate charge after money moves cannot prevent it.

## Describe effects precisely

A database handle alone tells a reviewer little about which records can change. Try stating the allowed changes and what must remain unchanged. For external operations, distinguish the effect from what the caller knows about it.

## Test recovery early

Run the three reading tests before committing to a parser or backend. For deterministic replay, identify where scheduling, time, failures and durable writes enter each scenario. Record the assumptions needed to recover safely.
