# Writing a contract

Everything needed to write a Rulebound program, for people and for coding agents. The exact rules are in the [language draft](design/specification.md).

## The loop

1. Write the types, the signature of `main` and its `ensures` lines. Say what must hold, not how it is computed.
2. Add an `example` for every answer and every boundary.
3. Write the rows.
4. `rulebound check FILE` until it passes. It stops at the first fault.
5. `rulebound test FILE`. A counterexample is a real input. Fix the rows or the guarantee, whichever is wrong.
6. `rulebound prove FILE`. See [when a proof stays open](#when-a-proof-stays-open).
7. Break a copy of the program on purpose, without its examples, and run `test`. Give a wrong answer in one row, or move a boundary in both rows that share it, since exactly one row must still apply. If nothing complains, the guarantees are too weak.

Never weaken a guarantee only to make it pass. If one has to change, say so to the person who relies on it.

## A program

```rule proves
// A login is locked for a while after three failures.
type Count = Int where self >= 0
type Login = { failures: Count, locked_until: Int }
type Answer = Allow | Wait(Int)

fn main(login: Login, now: Int) -> Answer
  ensures (result == Allow) == (login.failures < 3 or now >= login.locked_until)
  ensures result is Wait(_) implies result == Wait(login.locked_until - now) and login.locked_until > now
  when login.failures < 3 => Allow
  when login.failures >= 3 =>
    when now >= login.locked_until => Allow
    when now < login.locked_until => Wait(login.locked_until - now)

example main(Login { failures = 2, locked_until = 100 }, 50) == Allow
example main(Login { failures = 3, locked_until = 100 }, 50) == Wait(50)
example main(Login { failures = 3, locked_until = 100 }, 100) == Allow
```

- One file is one program, with exactly one `main`. Its parameters are what the code around it passes in.
- `requires` is what the caller must establish. `ensures` is what the function promises, and `result` is its answer.
- A function has either `when` rows or a `match` with rows. **Exactly one row must apply to every input.** The order of rows means nothing.
- A result may be a set of rows of its own, as deep as needed. It may rely on the row above it.
- Functions may call themselves, `main` too, and guarantees may call your functions.
- A function without a condition has the single row `when true => ...`.
- An expected refusal is a variant of the answer, not a broken `requires`.
- Nothing reads a clock, a file or a network. Pass the time in, and return what should be done.

## The whole language

| Part | Form |
|---|---|
| Numbers and truth | `Int` without a limit, `Bool` |
| Lists | `List<Int>`, `[]`, `[1, 2]`, `xs + ys`, `xs[0]`, `xs[1:]`, `xs[a:b]`, `len(xs)` |
| Restricted type | `type Amount = Int where self > 0` |
| Record | `type Account = { id: Int, balance: Int }`, `Account { id = 1, balance = 5 }`, `a.balance`, `a with balance = 3` |
| Variants, at least two | `type Outcome = Paid(Int) \| Pending`, `Paid(3)`, `Pending` |
| Shape test | `o is Paid(_)`, `o is not Paid(_)` |
| Compare | `==`, `!=`, `<`, `<=`, `>`, `>=`, `x in xs`, `x not in xs`, `i in 0..n` |
| Combine | `and`, `or`, `not`, `implies` |
| Arithmetic | `+`, `-`, `*`, `/`, `%`, `min(a, b)`, `max(a, b)`. A divisor must be positive, and division rounds down |
| Every and some | `all(x in xs, x > 0)`, `any(i in 0..len(xs), xs[i] == 3)` |
| Order and content | `ordered(xs)`, `multiset(xs) == multiset(ys)` |
| Match | `match a, b` with rows such as `Paid(n), _ => n` |
| Name a result to use it twice | `match f(x)` with the one row `r => r + r`. There is no `let` |

Types and variants start with a capital, everything else with a small letter. Clauses are indented under their function. `and`, `or` and `implies` stop as soon as the answer is known, so `len(xs) > 0 and xs[0] > 3` is safe. There are no strings, no loops, no `if`, no type parameters and no imports. Repeat with recursion, and stand in for texts with numbers, since most decisions only compare them.

## Write this, not that

| Write | Not | Because |
|---|---|---|
| A row for each remaining variant | `_ => ...` after a row for one variant | `_` also matches that variant, so two rows apply |
| `when x <= 0 => ...` | `otherwise => ...` or `else` | Each row says its own condition |
| Two rows | `if x > 0 then 1 else 0` | There is no `if` |
| `when len(xs) > 0 and xs[0] > 3` | `when xs[0] > 3` | Every condition is evaluated for every input. Another row does not protect it |
| `0 < x and x < 10` | `0 < x < 10` | Comparisons do not chain |
| `x not in xs` | `not x in xs` | `not` binds stronger than `in` |
| `P { a = x }` | `P { a: x }` | The colon belongs to types |
| `len(xs)`, `and`, `or` | `xs.len()`, `&&`, `\|\|` | |
| `o == Paid(3)` | `o is Paid(3)` | `is` takes a shape with at least one `_`, a whole value takes `==` |
| `Paid(v) => ...` with rows below it | `Paid(v) when v > 0 => ...` | A result may be a set of rows of its own, one level deeper |
| A new name in a pattern | A name already in use | Names cannot be hidden |
| One function with a parameter that says which case | Two functions that call each other | Only a function calling itself is supported |

The first one surprises most people:

```rule fault
type Outcome = Paid(Int) | Pending | Failed

fn main(o: Outcome) -> Bool
  match o
    Paid(_) => true
    _ => false
```

`test` answers `2 rows match` for `Paid`. List the others instead:

```rule proves
type Outcome = Paid(Int) | Pending | Failed

fn main(o: Outcome) -> Bool
  ensures result == (o is Paid(_))
  match o
    Paid(_) => true
    Pending => false
    Failed => false
```

## Guarantees worth having

- **Say when each answer comes and when it does not.** `(result == Refused) == (n > balance)` says both. `implies` says only one.
- **Do not repeat the code.** `ensures result == compute(x)` over a row that calls `compute(x)` always proves and says nothing.
- **Mind equal entries.** `x in xs` does not count, so it says nothing about the second of two equal entries. `multiset` does.
- **Say what stays unchanged**, such as `ensures result.id == a.id`.
- **State a rule about two calls as a function of its own**, with `ensures result`:

```rule proves
type Natural = Int where self >= 0

fn main(minutes: Natural) -> Natural
  ensures result <= 2000
  when true => min(minutes * 5, 2000)

// Staying longer never costs less.
fn longer_costs_more(short: Natural, long: Natural) -> Bool
  requires short <= long
  ensures result
  when true => main(short) <= main(long)
```

## When a proof stays open

`prove` has three answers. Exit code 0 means proved, 1 means it found an input that breaks the program, and 3 means unresolved: it neither proved the program nor found a fault. **Unresolved is not a pass.**

One open obligation leaves the whole program unproved, so most lines only repeat which ones failed. Look for the lines that name a cause:

```
rulebound prove FILE | grep -E 'counterexample|unresolved' | grep -v 'Failed:'
```

This program is right, and still open:

```rule open
type Cents = Int where self >= 0

fn main(prices: List<Cents>) -> Int
  ensures result >= 0
  when true => total(prices)

fn total(prices: List<Cents>) -> Int
  when len(prices) == 0 => 0
  when len(prices) > 0 => prices[0] + total(prices[1:])
```

`main` relies on something `total` never promised. Add `ensures result >= 0` to `total`, and it proves.

| The line says | Try |
|---|---|
| `a postcondition could not be proved` | First ask whether it is true: run `test` with `--bound 5000`. If it is, give the function that is called the guarantee you rely on, as above |
| The same, with a function that walks a list to test each element | Write the test with `all` or `any` |
| The same, with a rule about two calls | State it as a function with `ensures result`, and use it as a condition where you need it: `when longer_costs_more(a, b) => ...` |
| The same, with a rule about a whole list | Spell out the list facts it needs, see [below](#a-rule-about-a-whole-list) |
| `upper bound below lower bound or above length of sequence` | A slice such as `xs[a:b]` may reach past the end. Put `b <= len(xs)` in front of it, or say it without a slice |
| `termination is not shown` | Recurse on `xs[1:]`, or count down to 0. Counting up to a limit is not recognized |
| `the backend cannot use this range test` | Use the name as an index, as in `xs[i]`, and not only in a comparison or sum |
| `the backend ran out of time` | Split the function, and give each part a guarantee |
| `the backend could not be started` or `unavailable` | Install Dafny, see the [README](README.md#try-it) |

### A rule about a whole list

Split the rule into the empty list and the rest, and spell out what taking the first entry off does. That looks too obvious to say, but the proof below stays open without either of the two `[1:]` facts:

```rule proves
fn main(xs: List<Int>) -> Int
  when len(xs) == 0 => 0
  when len(xs) > 0 => xs[0] + main(xs[1:])

// One more number at the end adds exactly that number.
fn one_more(xs: List<Int>, y: Int) -> Bool
  ensures result
  when len(xs) == 0 => (xs + [y])[1:] == [] and main(xs + [y]) == main(xs) + y
  when len(xs) > 0 => (xs + [y])[1:] == xs[1:] + [y] and main(xs + [y]) == main(xs) + y
```

The step from the rest of the list to the whole list is tried for you. If it is not found, add it with `and`, here as `one_more(xs[1:], y)`.

If a proof stays open, say so and leave the guarantee in. An honest open guarantee is worth more than a weak proved one.
