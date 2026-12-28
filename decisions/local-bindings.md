# Local bindings (L1, immutable)

**Decided by the owner on 2026-12-20: C and S approved, A and B rejected, as recommended.** No new binding form comes in 0.3. A name bound by a pattern, a binder or a `let` may not equal a visible name. Nothing is built yet. The binder half of S is built with C2 and the pattern half with M2, where name rows reach guards.

Deferred out of 0.2 by the owner on 2026-12-20. The host port was done, so the draft came back for a decision. The draft of 0.2 stands unchanged below as the expression form. The sections before it were added on 2026-12-20 from the X1 evidence and from the rewrites done for the [pattern matching record](pattern-matching.md).

## Decision asked

Pick one of A, B and C, and decide S.

| Choice | Form | Recommendation |
|---|---|---|
| A | The expression form, `let name = value then body`, as drafted in 0.2 | Reject. A match row already does this, see below. |
| B | The clause form, `let name = value` as a clause of the function | Approve only if [nested bodies](pattern-matching.md) are rejected |
| C | No new binding form in 0.3 | Approve if nested bodies are approved |
| S | A pattern variable that equals a visible name becomes an error | Approve, whichever of B and C is chosen. See Shadowing. |

The recommendation depends on item A of the pattern matching record, so decide that one first.

- **Nested bodies approved.** C. A name row then answers 3 of the 6 requests without new syntax. What is left is repetition across `ensures` clauses, 2 minor items in 2 programs, and B can still be added for them after M2 is measured.
- **Nested bodies rejected.** B. A name row then answers 1 request and the clause form 4.

## What the language already has

A match row whose pattern is a bare name binds the value. This runs today, and it replaces `from_counts` in program 03 with all 12 examples passing:

```
fn main(ballots: List<Int>, n: Int) -> Outcome
  requires n > 0
  requires valid(ballots, n)
  ensures decided(ballots, n, result)
  match tally(ballots, n)
    counts => verdict(lead(counts, 1, Lead { who = 0, votes = counts[0], shared = false }))
```

The specification allows it and never shows it, and the author of the X1 programs did not find it. The name is visible in the result of its row. It is not visible in guards, since a `match` body has none, and not in contracts.

If nested bodies are approved, the rows under a name can be `when` rows, so the name reaches guards as well:

```
when len(words) > 0 =>
  match width(current) + 1 + words[0]
    next =>
      when next <= w => wrap(words[1:], push(current, words[0]), w)
      when next > w => [current] + wrap(words[1:], [words[0]], w)
```

That is two lines and four columns more than a `let` would take. It needs no new concept.

## Shadowing

A name bound by a match row shadows a parameter of the same name without a message today. `match len(xs) + 1` with the row `w => w + w` returns 6 for `main(10, [1, 2])`, where `w` is also a parameter. X1 noted this as an ambiguity of the specification.

- Both `let` forms below never shadow, and the binder of `all` and `any` in the [collection record](collection-operations.md) does not either. If name rows become the way to name a value, the language has two rules.
- **S makes it one rule.** A name bound by a pattern, a binder or a `let` may not equal a name visible at that point: a parameter, a name bound by an enclosing row or binder, or `result` in an `ensures`. Names of functions do not count, as for parameters today.
- S turns a program that is accepted today into an error. Two approximate scans, one of them by the independent review, found no row that shadows a parameter in the 27 programs or in the programs of the recorded cases.
- Without S the two rules stay under either choice: with B a `let` refuses to shadow and a pattern does not, with C a binder of `all` refuses and a pattern does not.
- The draft of the expression form below also counts a function name as a clash. Under S it would not.

## Evidence since the draft

X1 filed 7 items under local bindings, in 7 of 10 programs, all but one of minor severity ([report](../design/unfamiliar.md)). One of them, O1, asks for an `otherwise` row and is item D of the pattern matching record. Its repeated expressions come from writing the complement by hand. That leaves 6 requests for a name. The author asked for one that is visible in guards, results and `ensures` clauses.

| X1 item | Program | Repetition today | A name row today | A name row with nested bodies | Expression form | Clause form |
|---|---|---|---|---|---|---|
| O5 | 03 | `from_counts` exists only to name the tally | Yes | Yes | Yes | Yes |
| O8 | 04 | `width(current) + 1 + words[0]` in two guards | No | Yes | No | No. `words[0]` is undefined for an empty list. |
| O9 | 05 | `days_in(d.month, d.year)` 3 times across guards | No | Yes | No | Yes |
| O12 | 06 | `any_match(rules, req, Deny)` 6 times across `ensures` clauses | No | No | No | Yes |
| O14 | 08 | `merge3(...)` once in each of 3 functions | No | No | No | No. No binding reaches across functions. |
| O19 | 10 | `w.held + [seq]` 5 times across `ensures` clauses and a row | No | No | No | Yes |
| Answered | | | 1 | 3 | 1 | 4 |

- The expression form answers no X1 item that a name row does not answer today.
- With nested bodies, what is left for a `let` is repetition across `ensures` clauses: O12 and O19, two minor items in two programs. Only the clause form answers them.
- The first column of answers is a gap in the specification, not in the language. Showing a name row there costs one paragraph.
- O1 in program 01 repeats `rested(...)` 3 times across guards. A name row with nested bodies and the clause form each bring that to 1.

The two drivers of the draft: `level(b, now)` stands 7 times in `main` of `token_bucket.rule`, 2 of them in `ensures` clauses. A name row with nested bodies brings that to 3, the clause form to 1. `loadable(s)` stands 5 times in `main` of `crate_split.rule`, 1 of them in an `ensures` clause. A name row with nested bodies brings that to 2, the clause form to 1.

## The clause form

```
fn main(b: Bucket, now: Int, cost: Cost) -> Verdict
  requires b.tokens <= b.cap
  requires now >= b.last
  let have = level(b, now)
  ensures (result == TooLarge) == (cost > b.cap)
  ensures admits(result) == (cost <= have)
  ensures fresh(result, b.cap, now)
  ensures spends(result, have, cost)
  when cost > b.cap => TooLarge
  when cost <= b.cap and cost <= have => Admit(stamp(b, now, have - cost))
  when cost <= b.cap and cost > have => Wait(stamp(b, now, have), cost - have)
```

- A function may carry `let` clauses after its `requires` clauses and before its `ensures` clauses. The grammar becomes `requires* let* ensures* body`.
- The name is visible in later `let` clauses, in every `ensures` clause and in the whole body. It is not visible in `requires`.
- **Defined for every valid input.** Each `let` is evaluated once per call, after the parameters and `requires` clauses hold, in source order. It must be defined whichever row is chosen, the rule guards already follow. A value that exists only in some rows cannot be a `let` clause.
- The binding is immutable and never shadows. A clash with a parameter, a pattern variable, another `let` or `result` is an error. Names of functions do not count, as for parameters today.
- The binding takes the type of its value. An empty list needs a type from context, so `let xs = []` is an error.
- A `let` is part of what a caller reads, since an `ensures` may use the name. It names a value of the inputs and promises nothing by itself.
- `let` becomes a reserved word. No program in the corpus uses it as a name.
- **Verifier.** One definition at the top of the translated function, and the same definition in front of each `ensures` that uses the name. The obligations of the value are checked once, under the `requires` clauses.
- **Cost against the expression form.** The value is computed even when the chosen row does not use it. Purity makes that invisible except in steps.

What it does not do: bind inside one row (O8). A name row under that row does, once nested bodies exist.

## The expression form (draft of 0.2)

### Proposal

```
let name = value then body
```

The form is an expression. `name` is visible only in `body`. The binding is immutable, never shadows, and cannot be assigned.

### Why `then`

`in` is already the membership comparison. In `let x = a in b`, the initializer `a in b` is a valid membership test, so the parse is ambiguous. `then` has no operator meaning, so the initializer ends unambiguously. No word becomes reserved. `let` starts a binding only at `let <identifier> =`, and `then` is recognized only as the delimiter after that initializer. Every other use of `let` stays a valid identifier, including a function called `let`.

### Alternatives

| Option | Cost |
|---|---|
| Existing helper function | No new syntax. Needs a name, explicit parameters and a second definition for each reuse. |
| `let name = value in body` | Needs a parenthesized initializer or a special parse rule. Easy to misread. |
| `let name = value then body` | Recommended. No new reserved word. |

### Rules

- **Precedence.** `let` is the loosest form. The initializer and body are full expressions. The body extends as far right as layout allows.
- **Scope.** The name is not visible in its own initializer.
- **No shadowing.** A clash with a parameter, pattern variable, enclosing binding or function is an error.
- **Types.** The binding takes the initializer's type. An empty list initializer has no context, so `let xs = [] then ...` is an error.
- **Evaluation.** The initializer runs eagerly, exactly once, and only when the `let` is reached, even when the body never uses the name. A `let` on the right of `and`, `or` or `implies` stays skipped when the left side decides. Nothing is hoisted into guards.
- **Spans.** The name, initializer and whole expression each keep their own source span.
- **Cycles.** Contract and recursion checks traverse both initializer and body. A call in an initializer is a call edge.
- **Verifier.** Lower to one definitional equality for the name, typed exactly as the initializer. Every initializer obligation is checked under the path condition that reaches the `let`, even when the body never uses the name.

### Examples

The token_bucket Wait row calls `level` three times today, once in the guard and twice in the result. The proposal calls it twice, once in the guard and once in the result.

```
when cost <= b.cap and cost > level(b, now) =>
  let have = level(b, now) then
    Wait(stamp(b, now, have), cost - have)
```

The crate_split Pack result calls `loadable(s)` twice today. The proposal calls it once in the result. The guard calls it separately.

```
when loadable(s) >= s.crates =>
  let n = loadable(s) then
    Pack(Packing { per_crate = share(n, s.crates), packed = n, capped = times(s.layers, s.items_per_layer) > s.capacity })
```

## Reuse decision

- **Job.** Name a value once and reuse it, inside one expression (A) or across the clauses and rows of one function (B).
- **Verdict.** Generalize.
- **Concept.** A extends the pattern variable scope and the expression node seam in the parser and checker. B extends the clause list of a function and the parameter scope. No new concept is added by either.
- **Edge.** Parser and checker scope, the call edge in cycle checks, and the path condition in the verifier. For B also the contract a caller reads.
- **Searched.** let expression, initializer, scope, adapter, worker. No peer candidate matched adapter or worker.
- **Peers, patterns only, nothing copied.** An MIT licensed let expression node binds exactly, which fits our rule against a nondeterministic guess. An MIT and Apache-2.0 licensed resolver resolves the initializer before the pattern, which matches our scope rule.
- **Tradeoff.** The complexity cost is one contextual form and one node, plus a reading cost, since a reader must know that `let` is special only before an identifier and `=`. The gain is no repeated calls and no one-use helpers. Deferred are mutation, shadowing and annotated bindings.
