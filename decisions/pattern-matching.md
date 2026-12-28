# Pattern matching (M1)

**Decided by the owner on 2026-12-20: A and B approved, C, D and E rejected, as recommended, with everything listed under the decision table.** Nothing is built yet. M2 builds A and B. The text below is the record as it was decided on.

Written 2026-12-20 as a draft for the owner. The work item is M1 in the [0.3 plan](../roadmap/0.3-expressiveness.md). Seven programs were rewritten in the proposed syntax and their hand translations given to the backend. The files, the commands and the full findings are in [sketches/matching](sketches/matching/README.md).

## Decision asked

Approve or reject each item. They are independent.

| Item | Form | Recommendation | If rejected |
|---|---|---|---|
| A | A row's result may be a body: `when` rows or a `match`, indented under the row | Approve. It has three costs you should see first, under Costs. | `from_idle`, `keep_or_stop`, `pick` and the driver `later` stay |
| B | `value is Pattern` and `value is not Pattern`, a Boolean test with no bindings | Approve. The smaller gain of the two. | `is_open`, `is_value` and `is_conflict` stay, and `opens`, `closes` and the five rows of `pair` in `bracket_scan.rule` |
| C | A guard on a match row, `Closed(n) when n + 1 < limit => ...` | Reject. A covers it. | Nothing changes |
| D | An `otherwise` row | Reject for 0.3. It removes a safety net for two minor requests. | The complement of the other guards is written by hand, as today |
| E | Or-patterns, literal patterns, `match` as an expression, a conditional expression | Reject for 0.3 | Nothing changes |

Approving an item also approves these, each stated in full below:

- With A: **a match row with a bare name becomes the way to name a value inside a row.** The form exists today. With A it reaches guards, and the [bindings record](local-bindings.md) builds its recommendation on it. Such a name shadows an enclosing one silently today, which item S of that record would turn into an error.
- With A: the way a nested body is named in a fault, that nesting has no depth limit, and the rule under Costs for a helper that carries an `ensures`.
- With B: `is` becomes a reserved word. Six recorded cases use it as a generated name and need new inputs.
- With D: `otherwise` becomes a reserved word, and a form that is valid today changes its meaning, see D.

The plan asked for a choice between guarded rows and or-patterns. X1 asked for neither or-patterns nor anything they would solve, and it asked for a `match` inside a `when` row, which guarded rows cannot give. A answers both requests with one rule.

## Proposal

### A. Nested bodies

```
fn step(cfg: Config, b: Breaker, ev: Event, now: Int) -> Breaker
  match b, ev
    Closed(_), Request => b
    Closed(_), Success => Closed(0)
    Closed(n), Failure =>
      when n + 1 < cfg.threshold => Closed(n + 1)
      when n + 1 >= cfg.threshold => Open(now + cfg.cooldown)
    Open(t), Request =>
      when now >= t => HalfOpen
      when now < t => b
    // The other five rows are unchanged.
```

```
fn best(req: Version, have: List<Version>) -> Choice
  when len(have) == 0 => NoMatch
  when len(have) > 0 =>
    when not allows(req, have[0]) => best(req, have[1:])
    when allows(req, have[0]) =>
      match best(req, have[1:])
        NoMatch => Chosen(have[0])
        Chosen(w) =>
          when below(w, have[0]) => Chosen(have[0])
          when not below(w, have[0]) => Chosen(w)
```

- The grammar changes in one place. After `=>` stands an expression, as today, or a body. A body starts on the next line with `when` or `match`, which no expression can start with, and is indented deeper than every line of its row's head. The rows of one body share one indentation. An expression may still start on the line after `=>`.
- **Exactly one row at every level.** For every input that reaches a body, exactly one of its rows must match. A gap or an overlap is a definition error, as today. Reordering the rows of any one body preserves the result. The rule of the specification that every guard is evaluated and must be defined now holds per body.
- **A nested body is evaluated only when its row is chosen.** Its guards and its match subjects may rely on the row above. In the second example `have[0]` is read without repeating `len(have) > 0`. Sibling guards still do not protect each other.
- Names bound by the patterns of a row are visible in its nested body.
- The faults keep their class, exit code and wording. Rows are numbered within their body and already carry their line, as in `2 rows match, row 1 at line 9, row 2 at line 10`. A gap in a nested body adds where it is: `no row matches in the body at line 9, row 1: ...`.
- Nesting has no depth limit.

### B. Variant test

```
ensures (b is not Open(_) and no_failure(events)) implies result is not Open(_)
ensures (result is Value(_)) == well_formed(tokens, 0)
```

- `value is Pattern` is true when the value has the shape of the pattern. The pattern uses the existing pattern grammar and holds constructors and `_` only. A name in it is an error, so nothing is bound and no scope rule is needed. Payloads are still read by `match`.
- **The pattern holds at least one `_`.** A pattern without one is a complete value, and that comparison is `==`. So `t is Text` is an error that says to write `t == Text`.
- `is` and `is not` are comparisons, beside `in` and `not in`, with the same precedence. As with `not in`, the negation can also be written `not (v is P)`. Comparisons do not chain, so a test compared with another Boolean needs parentheses, as in the second line above. `not b is Open(_)` is the same mistake as `not x in xs` and gets the same type error.
- `is` becomes a reserved word. None of the 27 programs uses it as a name. Six of the 791 recorded cases do, in generated names. They test nesting depth, so they get new inputs with other names. Recording them again would turn them into tests of a reserved word.

### D. `otherwise`, if you want it

```
fn pair(a: Tok, b: Tok) -> Bool
  match a, b
    Open(x), Close(y) => x == y
    otherwise => false
```

```
when rested(cfg, st, now) and too_cold(cfg, temp) => State { mode = Heating, since = now }
when rested(cfg, st, now) and too_hot(cfg, temp) => State { mode = Cooling, since = now }
otherwise => st
```

- A body of either kind may hold at most one row `otherwise => result`. It matches exactly the inputs no other row of that body matches, wherever it stands, so reordering still preserves the result and overlap among the other rows is still an error.
- `otherwise` becomes a reserved word. Today it is an ordinary name, and `otherwise => false` as the only row of a one subject `match` is a valid row that binds the subject. None of the 27 programs and none of the recorded cases uses the word.
- **Who asked.** X1 items O1 and O8, both minor, each for a hand written complement of two guards. And `pair`, which is one row with B.
- **The cost.** A body with `otherwise` can never report a gap, neither at run time nor in a proof. A forgotten case falls into it. What is left to catch the mistake is a contract or an example that the wrong result violates. Measured on the rewritten `bracket_scan` with one guard mistyped as `len(stack) > 1`: without `otherwise` the backend rejects the body for the missing case, with it the backend's output is identical to that of the correct program (both files are under [checks](sketches/matching/checks)). The same mistake in today's syntax is also caught at run time, by an example.
- With A approved, most complements shrink to two rows under a shared row, which leaves less for `otherwise` to save.

## Evidence

X1 counted 8 pattern items in 5 of 10 programs and 11 extra helpers ([report](../design/unfamiliar.md)).

| X1 item | Program | Cost today | With A | With A and B |
|---|---|---|---|---|
| P1 | 01 | `from_idle`, `keep_or_stop` | 0 | 0 |
| P2 | 02 | `pick`, which builds both arms | 0 | 0 |
| P3 | 02 | `is_open`, `failures`, `admits` | 3 | 2 |
| P4 | 05 | 13 `m == k` tests in guards | Unchanged | Unchanged |
| P5 | 07 | `is_value`, `located` | 2 | 1 |
| P6 | 07 | `takes(tokens[0])` written 5 times | 5, unchanged | 5, unchanged |
| P7 | 08 | `is_conflict`, `settled` | 2 | 1 |
| P8 | 08 | `step` | 0 as rewritten, by naming a value in a match row. 1 if its five `ensures` are to be kept, see Costs. | Same |
| Helpers | | 11 | 7, or 8 with `step` kept | 4, or 5 with `step` kept |

The 4 helpers that stay, `failures`, `admits`, `located` and `settled`, each read a payload inside an expression. P6 asks for a name for `takes(tokens[0])`, which is a binding and not a matching question.

The two drivers named in the plan:

- **`later` in `caret_pick.rule`** exists only because a match row cannot test. With A it is gone and `newer` with it, see the second example above.
- **`pair` in `bracket_scan.rule`** takes five rows. With B it is one row, `a is Open(_) and b is Close(_) and kind(a) == kind(b)`, and `opens` and `closes` are gone. With D it is two rows. Its probe keeps its `2 rows match` diagnostic under every item, since no item changes the disjoint rule.

### What the rewrite measured

| Measure | Today | With A and B |
|---|---|---|
| Functions in the 7 programs | 67 | 56 as rewritten, 57 under the rule in Costs |
| Lines of code, without comments and examples | 377 | 353 as rewritten, about 10 more under that rule |
| Guard conjuncts repeated by sibling rows | | 18 fewer |
| Programs the backend proves | 4 | 3, and 4 once the companion of `caret_pick` is rewritten |
| Backend time per program | About 1 s | Unchanged |

- For every rewritten function, the backend proved that it returns what the original returns for all inputs. So every clause of a function that remains still holds, and no example changed. The independent review rebuilt these lemmas for all seven programs, and its files are kept under [checks](sketches/matching/checks). The clauses of the removed helpers are another matter, see Costs.
- No obligation changed its verdict except through the companion of `caret_pick`.
- The translation rejects what it should. A gap in a nested body, an overlap in one, an `is` test against the wrong variant and a nested guard moved out of its row each fail the obligation that names them. The file for the gap is kept under checks. The other three were run in a scratch directory and are not kept.
- A failing guarantee is now reported at the nested row, where it used to be reported at the call of a helper.
- Removing a helper saves lines. Nesting only to drop a prefix that two rows share adds one line each time.

### Naming a value in a match row

A row whose pattern is a bare name binds the value, in the language as it is today:

```
when i < len(base) =>
  match merge3(base[i], ours[i], theirs[i]), walk(base, ours, theirs, i + 1)
    Take(s), rest => rest with merged = [s] + rest.merged
    Conflict(_, _), rest => Acc { merged = [base[i]] + rest.merged, clashes = [i] + rest.clashes }
```

Program 08 needs this once `step` is gone, or the recursive call would be written four times. So approving A also gives a name that is local to a row, without new syntax. The [local bindings record](local-bindings.md) counts what that leaves for a `let`.

## Costs

Three things the rewrite found that the idea alone did not show.

- **A nested body cannot carry a contract.** The clauses of a removed helper are gone from the text: 7 `ensures`, 2 of `keep_or_stop` in program 01 and 5 of `step` in program 08, and 3 `requires`, 2 of `from_idle` and 1 of `keep_or_stop`. The `requires` were obligations at the one call and are met by the row above. Of the `ensures`, one fact is now promised nowhere: that a running plant which is still needed keeps its state. No caller relied on it and the backend needed none of the seven. This is a loss of stated guarantees, and the rule of the project is that a guarantee is never weakened. So the rule proposed with A is: a helper is folded into a nested body only when it has no `ensures`, or when its `ensures` move to the enclosing function. The rule binds the comparison copies of M2 and any later rewrite of a fixed program. The language cannot enforce it on an author. The sketches predate the rule and break it twice. The two clauses of `keep_or_stop` can move to `main`, where they become four, one pair for each row that called it, and the backend proves them ([file](sketches/matching/checks/moved-clauses.01_thermostat.dfy)). The five of `step` cannot move, since they speak about the recursive result and a function may not appear in its own contract. Under the rule `step` stays, and the counts are the second ones in the tables above. A part of a table that deserves its own promise stays a function.
- **Generated inputs reach nested rows only through their function.** Today `step` in program 08 gets its own 250 inputs, all admitted, while `walk` admits 7 of 250. After the rewrite the rows that were `step` see only what reaches them through `walk`. Not measured, since the sketches cannot run. M2 measures in its evidence how many admitted inputs reach each nested body and treats a drop as a regression. The output of `test` does not change.
- **A companion that names a removed helper stops applying, without a message.** `proofs/best.dfy` names `newer` and `later`. The rewritten `caret_pick` is then open on `best` ensures clause 1. A rewritten companion proves it again, and the copy used is in the sketches. The fixed program does not change, so nothing regresses today. The comparison copy for M2 needs a new reviewed companion, and a skipped companion should be reported. Both wait on the owner's rule for [companion attachment](checked-induction.md).

Smaller ones: a `when` body under a row costs 2 columns and a `match` 4, so `best` reaches column 11 at its fourth level. The record sets no depth limit. The longest line of program 08 grows from 144 to 151 columns, because match subjects cannot wrap.

## Proof translation

| Form | Backend form |
|---|---|
| Nested body | The same guard variables, coverage assertion and pairwise disjointness assertions as today, placed inside the branch of the enclosing row, together with the subjects and pattern bindings of the nested match |
| `v is C(_)` | The discriminator test the translation already emits for a match row. A nested pattern is a conjunction of such tests. |
| `otherwise` | The last `else` branch. The coverage assertion of that body is dropped. |
| Guard on a match row | The row's discriminator test conjoined with the guard |

No candidate adds a kind of obligation. A nested body adds obligations of the existing kinds under a path condition.

Rules the build needs, each found by a failed first attempt:

- A subject or guard of a nested body that is evaluated outside its branch is wrong. In `walk` it fails the precondition of the recursive call.
- Nested guard variables need names by path, or they shadow.
- The measure search and the list hints walk one level of rows today and must walk all levels.
- A companion `call` hint is placed before the top level selection. It cannot be placed inside a nested row.

## Options cut

| Option | Why cut |
|---|---|
| C, guarded match rows | Tried on program 01: one flat table of 7 rows, 31 lines against 36 with A. It repeats `Idle` three times, carries 21 disjointness obligations in one body where A carries 9 in five, and on a row with two subjects the guard reads as if it belonged to the last one. It cannot express `walk`, `best` or `scan`, which need a `match` under a guard. With A approved it would be a second way to write the same table. |
| Or-patterns | No X1 item asks for them. They shorten `pair` from five rows to two, which B or D do better. |
| Literal patterns | One minor item (P4). The month table stays a list of guards. |
| `match` as an expression | Would also remove the 4 payload helpers. It puts rows and layout inside every expression, including contracts, where a reader should not have to follow cases. |
| `is` with bindings | Same gain as a `match` expression for payloads. Needs a rule for where a name bound inside `and` is visible. |
| A conditional expression | Solves `pick`. Outside a result position nothing in X1 needs it, and in a result position A serves. |
| A wildcard with lower priority | Breaks the rule that reordering rows preserves the result. |

## What stays inexpressible

A payload cannot be read inside an expression, so the 4 helpers above stay. Integer literals cannot be patterns. `kind` in `bracket_scan.rule` and its made up value for `Text` stay under B, because the one row `pair` calls it. Under D, or with today's five rows, `kind` could go once `scan` matches the token in a nested body.

## Complexity ledger

| Item | Payer | Kind | Decision |
|---|---|---|---|
| A helper function for every test under a match row and every match under a guard | Author, reader | Accidental | Remove with A |
| A helper function for every "is it this variant" | Author, reader | Accidental | Remove with B |
| Repeating a guard prefix in every sibling row | Author, reader | Accidental | Remove with A |
| Layout with more than one level | Reader, parser | Essential for A | Keep. Match rows are already a loop that tracks indentation. `when` rows are parsed as clauses of the function and become such a loop. |
| A row result that is a body, in the model and so in the checker, runtime, generator and verifier | M2 | Essential for A | Keep. This is the largest build of the three records. |
| One reserved word, `is` | Author | Essential for B | Keep |
| Two spellings of one test | Reader | Accidental | Removed by the rule that an `is` pattern holds a `_` |
| Guarded rows beside nested bodies | Reader | Accidental | Cut, one way to split a row |
| Explicit complement of the other guards | Author | Essential today | Keep unless D is approved. It is what makes a gap detectable. |

## Reuse decision

- **Job.** Choose one result from a table of cases when a case needs a further test or a further table.
- **Verdict.** Generalize.
- **Concept.** The body with its rows and the exactly one rule. The pattern grammar, including the bare name that binds. The comparison words `in` and `not in`. The guard variables and assertions of the proof translation.
- **Edge.** Nothing leaves the compiler. New are one grammar alternative for a row result and one comparison operator.
- **Searched.** The body and row parser, the match and guard emission in the verifier, section 3 of the specification, the stress report and its `pair` probe, the scope rationale for guards and wildcards. Bodies and patterns fit partly. Nothing else selects a result.

## Prior art

Searched the owner's other local projects for match guards and unique hit tables and found none. Then searched papers, standards and compiler notes.

| Source | License | Pattern | Take |
|---|---|---|---|
| The decision table standard with hit policies | Standard | The unique policy is our rule. Uniqueness and completeness are two separate properties. The first-match policy is the ordered alternative. | Pattern. Both properties are checked per body. |
| A paper on solver checked pattern matching with guards | Paper | Exhaustiveness, disjointness and reachability of every case are proved per match, guards included | Pattern. Reachability of a row is not checked here and is out of scope. |
| A coverage checker of a functional language compiler | Paper | With first-match rows and guards, static coverage is undecidable and guarded rows count as able to fail | Skip. Our check is by run and by proof, not by syntax. |
| A contract language whose contract cases must be disjoint and complete, with an `others` case | Reference manual, recalled and not read again | `others` is the complement of the listed cases and does not depend on position | Pattern for D |
| The two sources in the [scope rationale](../design/scope.md) | MIT, Apache 2.0 | Keep every matching row for the diagnostic | Already taken |

## Notes for M2

- The `pair` probe keeps its diagnostic. New focused tests: a gap and an overlap inside a nested body, each reported with the line of that body, a nested guard that reads what its row established, a row head that continues on a second line with a body under it, and `is` on a nested pattern and on a pattern without `_`.
- Two layouts differ by their first word only: an expression on the line after `=>` and a body there. A forgotten `match` line makes the first nested row read as the result, and today's message for that points at the wrong place. M2 words that message.
- Wrong variants that a real counterexample rejects: a nested body whose two guards both include equality, and an `is` test against the wrong variant.
- Admitted inputs per nested body are part of the evidence of M2, see Costs. A helper with an `ensures` is not folded away, see Costs.
- The comparison copies under `examples/variants/` are `caret_pick` and `bracket_scan`, as the plan says.

## As built

M2 built A and B on 2026-12-21. Its evidence is in the [0.3 plan](../roadmap/0.3-expressiveness.md). What the build adds to the text above:

- **Reach of generated inputs.** The cost named under Costs was measured and is real. `test` finds 27 of 80 planted gaps inside nested bodies, where it finds 77 in the helpers they replaced. `prove` names the body for all 80. The numbers are in the [benchmark guide](../benchmarks/README.md). The generator was not changed.
- **Companions.** Attachment stays by name and the copy of `caret_pick` has no companion, by an agent decision in [decisions](README.md). It is open on `best` ensures clause 1.
- **A pattern after `is`** is checked against the type of its value first. The advice to write `==` is given only for a well typed pattern without `_`.
- **A pattern name against an enclosing binder** cannot occur, since a `match` cannot stand inside the test of a binder. The rule covers a binder inside a nested body and a name in an `is` pattern.
- **Depth.** A nested body costs three frames, so about 1659 levels fit before the resource limit.
- **The copies** are `caret_pick`, `bracket_scan` and the unfamiliar programs 01 and 07. Programs 02 and 08 keep their C2 copies, and their rewrites stay in the sketches.

