# Matching sketches

**Read with the record.** This is the report as written against the first draft of [the record](../../pattern-matching.md). The record was revised from it afterwards and again after an independent review. A problem listed here is either answered in the record or named there as a cost or a limit. The sketches cannot be parsed or run by the tool, since the syntax is not built.

Evidence for [the pattern matching record](../../pattern-matching.md), gathered on 2026-12-20. Nothing here is built. Seven programs were rewritten by hand with items A (nested bodies) and B (`is`, `is not`) only. Each rewrite was translated by hand into proof source and given to the backend. The sketches cannot be parsed, run or tested by the tool, since the syntax does not exist.

## Files

| File | Content |
|---|---|
| `NAME.rule` | The whole program in the proposed syntax |
| `NAME.dfy` | Its hand translation. Untouched functions are the output of `rulebound emit` byte for byte. Lines marked `/*#new*/` are added or moved obligations. |
| `option-c-thermostat.*`, `option-d-bracket_scan.*` | The comparison with items C and D |
| `07_stack_calculator.p6-inline.*` | A rejected variant for item P6 |
| `caret_pick.companion.dfy` | An adapted copy of `proofs/best.dfy`. Not a program. Do not run it alone. |
| `caret_pick.with-companion.dfy` | `caret_pick.dfy` with that copy attached by hand |

Nested guard variables are named by path. `g1_0` is the first row of the body under row 2. `s1_0` is the first subject of a match under row 2.

## How to rerun

At the project root:

```
B=.tmp/spikes/cases/.local/backend
for f in decisions/sketches/matching/*.dfy
do
  [ "${f##*/}" = caret_pick.companion.dfy ] && continue
  "$B" verify "$f" --verification-time-limit 20 --cores 1
done
```

The baseline for an original program is `target/release/rulebound emit examples/.../NAME.rule > /tmp/NAME.dfy`, then the same backend command on that file. For `caret_pick` the baseline is also `target/release/rulebound prove examples/stress/caret_pick.rule`.

## Results

Lines are non-blank, non-comment, non-example lines. Level 1 is the body of a function, level 2 a body under one of its rows. A repeated guard conjunct counts once for every copy that nesting removes. Backend cells are verified, errors and wall time. No run printed a warning.

| Program | Functions | Lines | Deepest level | Conjuncts removed | Backend before | Backend after | Proof before | Proof after |
|---|---|---|---|---|---|---|---|---|
| 01_thermostat | 6 to 4 | 39 to 36 | 3 | 1 | 7, 0, 0.8 s | 5, 0, 0.8 s | Proved | Proved |
| 02_circuit_breaker | 9 to 7 | 61 to 57 | 2 | 0 | 10, 0, 1.0 s | 8, 0, 0.9 s | Proved | Proved |
| 05_calendar_date | 8 to 8 | 42 to 43 | 2 | 1 | 8, 1, 0.9 s | 8, 1, 0.9 s | Open: `day_of_year` ensures clause 1 | Open: the same clause |
| 07_stack_calculator | 8 to 7 | 56 to 54 | 2 | 3 | 9, 0, 1.0 s | 8, 0, 0.9 s | Proved | Proved |
| 08_config_merge | 11 to 9 | 64 to 56 | 3 | 3 | 10, 3, 1.1 s | 8, 3, 1.1 s | Open: `walk` ensures clauses 2 and 4, `main` ensures clause 1 | Open: the same three clauses |
| caret_pick | 10 to 8 | 38 to 38 | 4 | 2 | 21, 0, 1.4 s with the companion. 11, 1, 1.1 s without it. | 9, 1, 1.0 s as the tool would run it. 19, 0, 1.4 s with the adapted companion. | Proved, with `proofs/best.dfy`. `prove` exits 0. | Open: `best` ensures clause 1. Proved only with a rewritten companion. |
| bracket_scan | 15 to 13 | 77 to 69 | 3 | 8 | 15, 1, 1.1 s | 13, 1, 1.0 s | Open: `main` ensures clause 3 | Open: the same clause |
| Total | 67 to 56 | 377 to 353 | | 18 | | | 4 proved | 3 proved, 4 with the companion fixed |

The verified count drops because every removed helper was one verified unit. No obligation changed its status except through the companion of `caret_pick`.

Two more checks, both in a scratch directory and not kept here:

- **Same result.** For every rewritten function a lemma `new(args) == original(args)` under the function's own `requires` was added next to the emitted original. All of them verified, for the seven programs, both option files and the P6 variant. Examples cannot be run on the sketches, so this is the evidence that the rewrites compute what the originals compute.
- **The translation has teeth.** A gap in a nested body (`>` for `>=` in the Heating row) fails that body's coverage assertion. An overlap (`<=` for `<`) fails its disjointness assertion. `is` against the wrong variant in `located` fails the `located` clause of `scan` on the `Mismatch` row. A nested guard moved out of its row fails with an index out of range. A nested match subject moved out of its row fails the precondition of the recursive call.

## Friction items and drivers

| Item | Gone | Stays |
|---|---|---|
| P1 (01) | `from_idle`, `keep_or_stop`. Their rows sit under the three rows of `main`. | Nothing |
| P2 (02) | `pick`. Two nested bodies in `step`. Both arms are no longer built before the choice. | Nothing |
| P3 (02) | `is_open`. Its 9 calls are `b is Open(_)` or `is not`. | `failures`, `admits`. They read a payload. |
| P4 (05) | Nothing | All 13 `m == k` tests. Only `main` changed, see below. |
| P5 (07) | `is_value` is `result is Value(_)`. | `located` |
| P6 (07) | Nothing | `takes(tokens[0])` is still written 5 times. The token is still matched in 3 functions. |
| P7 (08) | `is_conflict` is `... is Conflict(_, _)`. | `settled` |
| P8 (08) | `step`, but only with a second match subject that binds `rest`. See the problems section. | Nothing |
| `later` | `later` and `newer`. `best` is the second example of the record, unchanged. | The proof, see the companion section. |
| `pair` | One row with B. `opens` and `closes` are gone. | `kind`, kept alive by `pair` alone. |

**Program 05.** Nesting helps once. In `main` the conjunct `d.day == days_in(d.month, d.year)` is written once, not twice, so `days_in(d.month, d.year)` appears 2 times and not 3. That costs one line. `days_in` was left alone. Nesting `m == 2` there saves a three word conjunct and adds a line. The record is right that this program barely changes.

**Program 07, item P6.** Nesting does not help `run` in the way P6 asks. `run` and `well_formed` lose 3 copies of a `len(tokens)` conjunct and gain 3 lines. The count of `takes(tokens[0])` stays 5, 3 in `well_formed` and 2 in `run`, because both rows of a nested body still name it. The placeholder `NESTED_P6` in the record is 5. The only way to lower it with A is to fold `apply` into `run` with a match under a when row (`07_stack_calculator.p6-inline.rule`). That gives 3, and it proves (7, 0). It also grows `run` from 6 body lines to 21, writes the recursive call 6 times and `Underflow(pos)` 5 times, and deletes the contract of `apply`. I reject it. What P6 wants is a name for `takes(tokens[0])`, which is a binding and not a matching question.

**Where the lines went.** Removing a helper saves lines. Nesting to drop a prefix that two rows share always adds one line. 05 grew, and `caret_pick` broke even.

## Contracts of removed helpers

A nested body has no place for a contract. Every clause a removed helper carried is gone from the text. No clause of a remaining function was changed, apart from the `is` spelling.

| Helper | Clauses lost | What the proof did without them |
|---|---|---|
| `keep_or_stop` (01) | `requires st.mode != Idle`, `ensures needed implies result == st`, `ensures not needed implies result == State { mode = Idle, since = now }` | The clauses of `main` are proved directly over the nested rows. Clauses 7, 10 and 11 of `main` say the stop case for a caller. The keep case, `needed implies result == st`, is promised by no remaining clause. `main` never promised it. |
| `from_idle` (01) | `requires st.mode == Idle`, `requires now >= st.since` | These were call site obligations. The match row and the clause of `main` now give the facts. |
| `step` (08) | 5 `ensures`: the length of `merged`, its head, its tail, and `clashes` with and without a conflict | Clause 1 of `walk` still proves. Clauses 2 and 4 of `walk` were open and stay open. The head and tail clauses were stated nowhere else and are now stated nowhere. They are facts about `merged` of the kind the open clause 1 of `main` needs. |
| `newer`, `later` (caret_pick) | No written clause. The generated obligations that their arguments and results are valid versions are gone with them. | The same checks appear inside the rows of `best`. |
| `pick`, `is_open`, `is_value`, `is_conflict`, `opens`, `closes` | None | Nothing to do |

If the owner wants a lemma about part of a table, that part has to stay a function. The record does not say this.

## Companion finding for caret_pick

`proofs/best.dfy` declares `f_newer` and `f_later` as targets and its lemma `BestStep` is stated with `f_newer(have[0], c)`.

- **The tool would skip the companion without a message.** `attach` in `src/verifier.rs` skips a companion when any of its targets is missing. So the rewritten `caret_pick` drops from Proved to Open on `best` ensures clause 1, and nothing says that a reviewed companion stopped applying. The stale check only fires when a target exists with a changed signature.
- **The companion needs a rewrite, not a trim.** With `newer` gone there is no named function for "combine the head with the tail choice". `BestStep` has to restate the nested rows of `best` by hand: `if c.C_NoMatch? || f_below(c.a_Chosen_0, have[0]) then C_Chosen(have[0]) else c`. The adapted copy deletes 2 target lines and changes 2 clauses. Attached by hand it verifies (19, 0).
- **Not checked:** whether the adapted copy passes the companion lint. The tool only uses the companions under `proofs/`, which I did not touch.
- A call hint is placed before the top level row selection. A lemma cannot be called inside a nested row. `BestStep` gets by because its conclusions are implications.
- Side note: `emit` already includes the companion for this program, so the emitted source proves as it is.

Any companion that names a helper which nesting removes will fail the same silent way.

## Layout rule against the parser

Read in `src/parser.rs`. The current behavior below was confirmed with `rulebound check` on scratch files.

**What fits.** Every token knows whether it starts a line and how far the line is indented. A row sets `base` to its own indentation, so deeper lines already belong to it. After `=>`, `when` and `match` cannot start an expression. Today they give `expected an expression, found 'when'`. One token of lookahead decides between a result and a nested body. `match_rows` is a closed loop that ends at the indentation of its `match` line and checks alignment. It can call itself.

**What does not fit yet.**

- `when` rows have no loop of their own. They are parsed inside `function()` as clauses, next to `requires` and `ensures`, with one shared indentation and the messages `clauses align with the first clause` and `a clause starts on its own line`.
- `WhenRow.result` and `MatchRow.result` are an `Expr`. A result that may be a body changes the model, and with it the checker, the runtime, the generated tests and the verifier. `body_exprs` and the measure search in the verifier walk one level of rows.
- The specification sentence "Greater indentation continues the preceding expression" is no longer true after `=>`.

**Ambiguities and traps.**

1. A result may start on the line after `=>` today. Two layouts that look alike now differ by their first word only.
   ```
       Chosen(w) =>
         later(have[0], w)
   ```
   is a result on a continuation line, and stays legal. With `when` in place of `later` it is a nested body.
2. A match row starts with a pattern, and almost every pattern is also the start of an expression. Forget the `match` line and the first nested row is read as the result.
   ```
       Chosen(w) =>
         NoMatch => Chosen(have[0])
   ```
   Today this reports `a match row starts on its own line` at the second `=>`. The message points away from the mistake.
3. A guard or a pattern list may continue on a deeper line. Nested rows are then allowed at the same indentation as that continuation, because the rule only asks for "deeper than its row".
   ```
     when i < len(ts)
       and ts[i] is Close(_) =>
       when len(stack) > 0 and stack[0] == k => scan(ts, i + 1, stack[1:])
   ```
   The same holds for a row with several subjects: `Closed(n),` on one line, `Failure =>` on the next, nested rows aligned with `Failure`. The rule should ask for deeper than every line of the row head, or for a head on one line.
4. Match subjects cannot wrap. The parser ends them at the end of the line.
   ```
       match merge3(base[i], ours[i], theirs[i]),
         walk(base, ours, theirs, i + 1)
   ```
   is `expected an expression, found end of input` today. If wrapping were allowed, the second line could not be told from a first row. A nested match starts 4 or more columns in, so its subject line gets long. The one in `walk` is 81 columns.
5. Rows at an indentation between two levels are an error, not a silent misreading. A row that is deeper than the outer rows and shallower than the nested ones hits the alignment check. That is the right outcome. The message will need to say which body.
6. Depth costs columns unevenly. A when body under a row costs 2 columns. A match under a row costs 4, for its head line and its rows. The rows of `best` start in column 11 at level 4. The record sets no depth limit.

## Options C and D

**C, guarded rows, on the thermostat.** 31 lines against 36 with A and 39 today. It proves (5, 0, 0.8 s). It reads as one flat table of 7 rows. The costs: `Idle` is written 3 times, the hand written complement `not rested(...) or (not too_cold(...) and not too_hot(...))` stays as it is, and one body of 7 rows carries 21 disjointness assertions where A carries 9 over five small bodies. C cannot express `walk`, `best` or `scan`, which need a match under a guard. On a row with two subjects, `Closed(n), Failure when n + 1 < cfg.threshold` reads as if the guard belonged to `Failure`.

**D, `otherwise`, on bracket_scan.** 66 lines against 69, 12 functions against 13. `pair` is two rows and reads its payloads by pattern, so `kind` and its made up value for `Text` are deleted. The complement `len(stack) == 0 or stack[0] != k` becomes `otherwise`. The backend result is the same (12, 1, the same open clause). The cost in the record is real and I measured it. With the first guard of the `Close` row mistyped as `len(stack) > 1`, the A and B translation fails the coverage assertion of that body. The D translation reports nothing new. The output is identical to the unmutated file.

## Problems with the proposal

1. **A proved program stops being proved, silently.** See the companion section. The record mentions companion attachment only as a note for a later copy. It should be in the decision, because approving A means `caret_pick` needs a new reviewed companion and the tool needs a message for a skipped one.
2. **Item A brings a local binding with it.** `step` in program 08 is not only "a match under a when row". Its parameter `rest` names the recursive result. Without a name, the nested rows would write `walk(base, ours, theirs, i + 1)` 4 times and evaluate it twice per key, which is exponential. The sketch gets out by adding a second match subject and a row pattern that is a bare name: `Take(s), rest => ...`. So a nested `match value` with a name row is a row local `let`. The local bindings record says that case can be decided after nested bodies. Approving A decides it. The owner should say whether this idiom is wanted.
3. **P8 is 0 only through that idiom, and P6 is unchanged.** The evidence table should say so. `NESTED_P6` is 5.
4. **`is` needs parentheses where the helper did not.** Comparisons do not chain, and a variant test is usually compared with another Bool. Three of the rewritten clauses need them: `(result is Value(_)) == well_formed(...)` twice and `(i in clashes) == (merge3(...) is Conflict(_, _))`. Without them the author gets `comparisons do not chain`. The helper call `is_value(result) == ...` read better.
5. **B makes second spellings.** `ts[i] == Text` and `ts[i] is Text` mean the same. So do `result is not Open(_)` and `not (result is Open(_))`, and the record's own example uses both in one line. The record should say whether `is` on a variant without payload is allowed and which negation is the one way.
6. **B's `pair` is what keeps `kind`.** Once `scan` matches the token under a when row, it binds the kind by pattern and no longer calls `kind`. The one row `pair` is then the only caller of `kind` and of its made up value. The five row `pair` of today, or the two row `pair` of D, would let `kind` go. The record lists `kind` under "what stays inexpressible". With A it stays only because of the B form.
7. **The flat B example in the record is not what A leads to.** `when i < len(ts) and ts[i] is Close(_) and len(stack) > 0 and stack[0] == kind(ts[i])` is better written as a match on `ts[i]` under `when i < len(ts)`. In the seven programs B earns its place in contracts and in `located`, not in guards.
8. **Nested rows lose their own test inputs.** Today every helper gets its own generated inputs. `step` in program 08 admits 250 of 250 while `walk` admits 7 of 250. After the rewrite the rows that were `step` are reached only through those 7 inputs of `walk`. The definition check "by run" finds a gap or an overlap in a nested body only for inputs that reach it. I did not measure this, since the sketches cannot run. The numbers are from `rulebound test` on the original.
9. **The translation table is incomplete.** Inside the branch go the guard variables and assertions, and also the match subjects and the pattern bindings of the row. A subject evaluated outside its row breaks `walk`. Nested variables need path names or they shadow. The head and tail hints and the measure have to be collected from nested rows too. I kept the tool's measures and hints as they were, which assumes that.
10. **The rule of one row is now a rule per path.** "Guard expressions must be defined even when another guard succeeds" holds inside one body only. Section 3 of the specification needs that sentence, and the diagnostics need a way to name a nested body, since "rows 1 and 2" is no longer unique in a function.
11. **"The parser already tracks the indentation of rows" is half true.** It does for match rows. See the layout section for when rows and for the model.
12. **Small.** `is` needs one `_` per payload, `Conflict(_, _)`. A function of one row still starts with `when true =>`, as `pair` does. Line length grows: the longest line of program 08 went from 144 to 151 columns.

What held up: every rewrite computes the same results as its original, no obligation got harder for the backend, wall time did not move, and a failing postcondition is now reported on a nested row and no longer on a helper call. In program 08 the report names the `Conflict` row, where it used to name the call of `step`.

## What was run and what was not

- Run: the backend on the 7 emitted originals, on `caret_pick` without its companion, on the 7 translations, the 2 option files, the P6 variant and the companion variant. `prove` on the original `caret_pick`. `test` on three originals for the admitted counts. `check` on scratch files for the layout questions. The equality and mutation checks above.
- Not run: anything on the `.rule` sketches. They were never parsed, type checked, executed or tested. The companion lint on the adapted copy. The `pair` probe and its `2 rows match` diagnostic. Any timing beyond one run per file on a machine that other work shared.

## Checks added by the independent review

The files under `checks/` were written by the reviewer session, not by the author of the sketches, and copied here afterwards.

| File | Content | Backend result |
|---|---|---|
| `equal.NAME.dfy` | The original and the rewritten functions of one program, with a lemma `Same_f` for each rewritten function that it returns what the original returns | Every `Same_` lemma verifies. The errors reported are the program's own open obligations, which appear once for each copy. |
| `mistyped-guard.nested.dfy` | `bracket_scan` with A and B and one guard mistyped as `len(stack) > 1` | The coverage assertion of that body fails |
| `mistyped-guard.otherwise.dfy` | The same mistake with an `otherwise` row | Same output as the correct program |
| `moved-clauses.01_thermostat.dfy` | Program 01 with the two `ensures` of `keep_or_stop` moved to `main` as four clauses | 5 verified, 0 errors |
