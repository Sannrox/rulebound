# Stress programs for draft 0.1

Ten programs under `examples/stress/` push the 0.1 surface into domains the gallery skips. Every number comes from `check`, `test` and `prove` runs at the default bound of 250 generated candidates per function, helpers included. Candidates are not admitted calls. Only candidates that satisfy the requires clauses and refinements are admitted and run.

## Results

All 88 examples passed and all 9937 admitted generated calls passed. 5 of 10 programs are fully proved. Open means the backend points to the listed obligations but withholds the whole proof, and it gives no semantic verdict on them.

| File | Domain | Functions | Examples | Admitted calls | Proof |
|---|---|---|---|---|---|
| [bracket_scan.rule](../examples/stress/bracket_scan.rule) | Multi kind bracket nesting against a pair deleting oracle | 15 | 9 | 1444 | Open, `main` ensures clause 3 (line 10) |
| [canal_lock.rule](../examples/stress/canal_lock.rule) | Canal lock with a safe state refinement | 10 | 11 | 168 | Proved |
| [caret_pick.rule](../examples/stress/caret_pick.rule) | Newest version admitted by a caret range | 10 | 10 | 2280 | Open, `best` ensures clause 1 (line 19) |
| [crate_split.rule](../examples/stress/crate_split.rule) | Capped shipment split into equal crates | 5 | 9 | 510 | Proved |
| [fifo_lots.rule](../examples/stress/fifo_lots.rule) | Oldest first stock picking | 8 | 7 | 1310 | Proved |
| [lift_next_stop.rule](../examples/stress/lift_next_stop.rule) | Next stop for a lift car | 11 | 7 | 1940 | Open, `nearest` ensures clauses 2 and 3 (lines 50, 51) |
| [parcel_check_digit.rule](../examples/stress/parcel_check_digit.rule) | Label check digit restated on the payload | 9 | 12 | 448 | Open, `main` ensures clause 2 (line 9) |
| [run_length.rule](../examples/stress/run_length.rule) | Run length encoding with a decoder as specification | 5 | 7 | 278 | Proved |
| [shift_rest.rule](../examples/stress/shift_rest.rule) | Minimum rest between unsorted shifts | 11 | 8 | 637 | Open, `find` requires clauses 2 and 3 (lines 18, 19) at its callers |
| [token_bucket.rule](../examples/stress/token_bucket.rule) | Refilling rate limiter | 6 | 8 | 922 | Proved |

## Friction by program

| Program | Main friction |
|---|---|
| bracket_scan | A wildcard cannot serve as an ordered fallback and match rows must be disjoint, so the two way decision in `pair` takes five rows (lines 83 to 89) |
| canal_lock | `fill` and `drain` mirror each other (lines 59 to 67) |
| caret_pick | `later` (lines 29 to 32) exists only because match rows carry no guards |
| crate_split | No multiplication or division, so `times` multiplies by recursive addition and `share` divides by recursive subtraction, and both state inequalities only (lines 53 to 55, 65, 66) |
| fifo_lots | `total` and `picked` are the same sum over two same shaped records (lines 51 to 59) |
| lift_next_stop | Direction dependent min and max take `closer`, `least` and `most` (lines 57 to 69) |
| parcel_check_digit | `init` is a recursive helper (lines 54 to 58) and weight 3 is written as a triple sum (lines 30, 38) |
| run_length | The decoder needs the `repeat` helper (lines 28 to 32) |
| shift_rest | The loop invariant takes five recursive predicates (lines 46 to 73) |
| token_bucket | `level(b, now)` appears seven times in `main`, as the one repeated expression |

In `crate_split`, `times(s.layers, s.items_per_layer)` appears six times and `loadable(s)` five times.

## Generator coverage

Raw candidate counts say little about coverage. `canal_lock` admits 20 of 40 `main` inputs, and those cover all four valid lock states with all five commands. That space is exhausted, so a larger bound adds nothing. The real gap is `shift_rest`, where `main` admits 3 of 30 and `find` admits 1 of 250. The 3 admitted `main` inputs are the empty list, one shift, and two copies of that shift, so no admitted input has a distinct pair.

## Proof notes

In `fifo_lots` the list head hint helped prove `total` and `picked` nonnegative through the positive `qty` refinement. It did not establish that a list is nonempty. The verified list head hint also moved `run_length` and `fifo_lots` from open to proved, which took the fully proved count from 3 to 5.

## Negative probes

Three small negative probes follow with their actual results.

```
type Tok = Open(Int) | Close(Int) | Text

fn pair(a: Tok, b: Tok) -> Bool
  match a, b
    Open(x), Close(y) => x == y
    _, _ => false

fn main(a: Tok) -> Bool
  when true => pair(a, Close(0))

example main(Open(0))
```

It fails with `run definition: pair(Open(0), Close(0)): 2 rows match`.

```
fn main(x: Int, xs: List<Int>) -> Bool
  when true => not x in xs
```

It fails with `check type: expected Bool, found Int`. The expression `not x in xs` is ambiguous. It can read as `(not x) in xs`, where `not` receives an Int, or as `not (x in xs)`. The checker takes the first reading. The valid spelling is `x not in xs`.

```
type Pair = { a: Int, b: Int }

fn main(p: Pair) -> Pair
  when true => p with a = 1 with b = 2
```

It fails with `check syntax: parenthesize a record copy used as an operand`.

## Scope for 0.2

1. **Generator coverage.** Admit valid inputs for refined records inside nested lists and for dependent cursors, so that shift outcomes are nontrivial.
2. **Proof help.** Add checked inductive facts and aim them at `nearest`, `best` and `find`.
3. **One language addition.** Propose immutable local bindings to remove repeated expressions such as `level(b, now)` and `times(...)`. They keep purity and short circuit evaluation. No syntax is implemented here.

Acceptance tests are all observable.

- `shift_rest` admits `main` and `find` inputs that produce both `Rested` and `Clash`, with the clash at a pair other than the first, and the admitted ratios beat 3 of 30 and 1 of 250.
- `canal_lock` still covers all 20 valid state and command pairs.
- The open clauses of `nearest`, `best` and the `find` callers are proved with no edit to program text. A deliberately wrong variant of each is still not proved.
- Every currently proved program stays proved, and all 88 examples and the three probes above keep their results.
- A binding in the right operand of `and` is not evaluated when the left operand is false. A binding cannot be reassigned. Rewriting `token_bucket` with one binding of `level(b, now)` leaves its examples and proofs unchanged.

## Deferred

- Arithmetic, until signed rounding and zero semantics are settled.
- Pattern extensions.
- Prefix slices.

## Reproduce

Run the project's `check`, `test` and `prove` subcommands on each file, keeping the default bound.

```
for f in examples/stress/*.rule; do
  python3 -B -m rulebound check "$f"
  python3 -B -m rulebound test "$f"
  python3 -B -m rulebound prove "$f"
done
```

Paste each negative snippet into its own file and run `check` on it.
