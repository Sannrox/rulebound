# Rulebound · Draft 0.1

**A function has one executable definition. Its guarantees describe what a caller may rely on if the definition changes.** The compiler checks the definition against the guarantees. A caller can use the same guarantees to check a returned value.

This is a proposal for review. The [six complete programs](programs.md) use the proposed surface syntax. The [experiment](shared-contracts.md) runs a smaller notation paired with separate typed signatures. A local reference compiler and checked interpreter run the examples under examples. No public API or release is committed.

## A first reading

```
fn main(xs: List<Int>) -> List<Int>
  ensures ordered(result)
  ensures multiset(result) == multiset(xs)
  when len(xs) == 0 => []
  when len(xs) > 0 => insert(xs[0], main(xs[1:]))
```

The caller gets every value in order, including duplicates. The author chose insertion sort. Another algorithm may replace it without changing either guarantee. The [full program](programs.md#sort) includes the helper and boundary examples.

## 1. Program and scope

A program is a closed collection of type declarations, named functions and examples. Exactly one function is named `main`. Its parameters and return type form the typed entry point. A host invokes it with values. Command-line parsing, serialization and process exit codes are outside the language.

Names are case-sensitive. Declarations may refer forward. A duplicate declaration, unbound name, ambiguous constructor or overloaded function is an error. Parameters and pattern variables are local. A pattern variable may not equal a name visible at that point, such as a parameter or a pattern variable of an enclosing row. A function may have no parameters, and then serves as a named constant, as in `fn limit() -> Int` with the one row `when true => 10`. `result` exists only in postconditions. Helpers are private. Implementations and contracts are pure. There are no ambient capabilities, mutable globals, nondeterministic reads or exceptions.

### Declaration grammar

```
program   = (typeDecl | function | example)+
typeDecl  = "type" Name "=" (record | variants | refinement)
record    = "{" field ("," field)* "}"
field     = name ":" Type
variants  = variant ("|" variant)+
variant   = Name ["(" Type ("," Type)* ")"]
refinement = Type "where" expression
function  = "fn" name "(" [field ("," field)*] ")" "->" Type
            ("requires" expression)* ("ensures" expression)* body
body      = ("when" expression "=>" result)+
          | "match" expression ("," expression)* row+
row       = pattern ("," pattern)* "=>" result
result    = expression | body
pattern   = "_" | name | Name ["(" pattern ("," pattern)* ")"]
example   = "example" expression
```

This grammar covers declarations. The expression rules below define the draft subset. Identifiers start with a letter, followed by letters, digits or underscores. Types and constructors start uppercase. Functions, fields and bindings start lowercase. Keywords are reserved: `fn`, `type`, `example`, `requires`, `ensures`, `when`, `match`, `where`, `with`, `and`, `or`, `not`, `implies`, `in`, `is`, `true` and `false`. So are `use`, `let`, `otherwise` and `import`, which have no meaning yet. Lines at column one start declarations. Indent clauses under a function and rows under a match. Greater indentation continues the preceding expression. A body that is the result of a row starts on the line after `=>` with `when` or `match`, is indented deeper than every line of the head of its row, and its rows align with its first row. Blank lines have no effect. A comment starts with `//` and ends at the newline.

## 2. Values and expressions

| Form | Meaning |
|---|---|
| `Int`, `Bool` | Mathematical integers and the values `true`, `false`. Overflow cannot silently change an answer. |
| `List<T>` | Finite immutable sequence. Literals use brackets. Empty lists require a type from context. |
| `type Amount = Int where self > 0` | The base type restricted by a pure Boolean expression. `self` denotes the candidate. A refined value can be used as its base. Narrowing requires establishing the predicate. |
| `type Account = { id: Int, balance: Cents }` | Named immutable record. Construct with `Account { id = 1, balance = 20 }`. Supply each field once. |
| `a with balance = b` | A copy of the same record replacing only the named field. Check the field type and retain other fields. |
| `type Outcome = Paid(Int) \| Pending` | Named sum. Construct by tag. Only a matching pattern can extract a payload. |

Type names are nominal for records and sums. Refinements restrict a base, so two refinements of the same base are compatible when the destination condition holds. No implicit numeric rounding, null, reference identity or recursive type declarations. All lists are homogeneous. Equality compares complete values structurally.

Decimal literals, names, variant construction, list and record literals, parenthesized expressions and named function calls are expressions. Arguments evaluate left to right. Operators bind from strongest to weakest as follows.

1. Field selection, zero-based indexing and slicing, written `a.id`, `xs[i]`, `xs[i:]`, `xs[i:j]`, `xs[:j]`. A slice holds the elements from position `i` up to but not including `j`. A missing `i` is 0 and a missing `j` is the length.
2. Unary minus and `not`.
3. Left-associative `*`, `/` and `%` on integers.
4. Left-associative `+` and `-` on integers. For lists, `+` concatenates lists of the same element type.
5. One comparison from `== != < <= > >= in`, `not in`, `is` or `is not`. Comparison is not associative. Writing `a < b < c` without parentheses is a syntax error. Use `a < b and b < c` instead. Nested parentheses are permitted. Order comparisons require integers. Membership takes an element and a list, or an integer and a range. A range `a..b` stands for the integers from `a` up to but not including `b` and is empty when `b <= a`. It stands only to the right of `in`, binds weaker than `+` and `-` and does not chain. `x in a..b` says `a <= x and x < b`, so `b` is not evaluated when `x` is below `a`. A binder evaluates both ends. `v is Pattern` is true when the value has the shape of the pattern, and `v is not Pattern` when it has not. The pattern holds constructors and `_` only, so it binds nothing, and it holds at least one `_`. A pattern without one is a whole value and is compared with `==`. The pattern must fit the type of the value. A test compared with another Boolean needs parentheses, as in `(r is Value(_)) == ok`.
6. Short-circuit `and`, then short-circuit `or`, then right-associative `implies`. An implication with a false premise skips its conclusion.
7. Record copy with `with`. Parenthesize copies used as operands.

Indexing requires `0 <= i and i < len(xs)`. Slicing requires `0 <= i and i <= j and j <= len(xs)`, so both ends may equal the length. Negative indices are invalid, and a slice whose end lies before its start is invalid, where a range with its end before its start is empty. A guard may establish bounds before reading. Sibling guards cannot do so.

`a * b` is the mathematical product. `a / b` and `a % b` require `b > 0`, as `xs[i]` requires an index in range, and a divisor that is not positive is a fault. Division rounds down: for `b > 0` the two results are the one pair of integers with `a == (a / b) * b + a % b` and `0 <= a % b` and `a % b < b`. The remainder is never negative, also for a negative `a`. Rounding up is written `(a + b - 1) / b`.

| Expression | Value |
|---|---|
| `7 / 2`, `7 % 2` | `3`, `1` |
| `-7 / 2`, `-7 % 2` | `-4`, `1` |
| `-(7 / 2)` | `-3` |
| `-1 / 2`, `-1 % 2` | `-1`, `1` |
| `0 / 5`, `0 % 5` | `0`, `0` |
| `7 / 0`, `7 % 0`, `7 / -2` | Fault: `divisor 0 is not positive`, `divisor -2 is not positive` |
| `2 * -3`, `-2 * -3` | `-6`, `6` |

`-7 / 2` is `(-7) / 2`, and `a / 60 * h` is `(a / 60) * h`. `not a % 2 == 0` is a type error, like `not x in xs`, since `not` binds stronger. `a // b` is `a` followed by a comment. `min(a, b)` and `max(a, b)` take two integers and are built-in names, so no function may take either name. On long numbers `*`, `/` and `%` cost extra steps of the execution budget, the length of one operand times the length of the other, counted in groups of nine digits. The divisor is checked before the steps are charged. Lists cost one extra step for every 16 elements: `+` and a slice by the list they build, and `==`, `!=`, `in`, `not in`, `ordered`, `multiset` and a call by the lists they read. A read also counts the records, variants and lists inside records and variants, each shared part as often as it occurs, and a long number inside a value as its length. A plain field is free. Checking a value against a type with refinements costs one extra step for every 16 lists, records and variants it enters.

The draft has five built-in collection operations. `len` counts elements. `ordered` tests nondecreasing integer order. `multiset` converts a list to element counts, comparable by equality. Empty and singleton lists are ordered. `all(x in xs, test)` is true when the Boolean `test` holds for every element of `xs`, and `any(x in xs, test)` when it holds for at least one. On an empty list `all` is true and `any` is false. All five operations are pure, and no function may take one of their names.

In `all` and `any`, `xs` is a list or a range, as in `all(i in 0..len(xs), i == 0 or xs[i - 1] <= xs[i])`. The name `x` is new and visible only in the test. It has the element type with its refinement and may not equal a name visible at that point: a parameter, a pattern variable of the enclosing row, an enclosing `x`, or `result` in a guarantee. The test must be defined for every element, also after the answer is known, so neither the answer nor whether the test faults depends on the order of the elements. When several elements fault, the report names the first. A test that reads a neighbour guards the read itself. The two forms nest and may appear wherever a Boolean expression may.

## 3. Selecting a result

A function has one body. Every valid input must match **exactly one** row. Reordering rows preserves semantics.

- In a `when` body, evaluate all Boolean guards on the original arguments. Guard expressions must be defined even when another guard succeeds. Evaluate only the chosen result. A single unconditional result uses `when true`. Short-circuit within one guard can protect an index access when a length check appears to its left. A sibling guard does not benefit and must be independently defined. In the rows below all guards are evaluated for every input, but short-circuit within the second guard prevents `xs[0]` from being read when `len(xs) == 0`.
  ```
  when len(xs) == 0 => Missing
  when len(xs) > 0 and xs[0] == target => Found(0)
  when len(xs) > 0 and xs[0] != target => Missing
  ```
- In a `match` body, evaluate the subjects once. Each row has one pattern per subject. A tag matches the same variant and recursively matches its payloads. A lowercase binding accepts any value of its position's type. A wildcard discards it. Bindings are unique within a row and visible only in its result. A row whose pattern is a bare name binds the whole subject, which names a value for that row, as in `Take(s), rest => rest with merged = [s] + rest.merged`.
- The result of a row is an expression or a body of its own. The exactly one rule holds for every body: of the inputs that reach a body, each matches exactly one of its rows. A nested body is evaluated only when its row is chosen, so its guards and subjects may rely on the row above, and it sees the names its row bound. Its sibling guards still do not protect each other.
  ```
  when len(have) == 0 => NoMatch
  when len(have) > 0 =>
    when not allows(req, have[0]) => best(req, have[1:])
    when allows(req, have[0]) => Chosen(have[0])
  ```
- A gap or overlap on a valid input is a definition error, even if overlapping results are equal. A wildcard has no special priority. Match coverage concerns valid combinations of subjects.
- Recursion is permitted. Every valid call must terminate. The checker may propose a decreasing measure and must justify it. A finite execution budget cannot establish termination. Mutual recursion is deferred.

## 4. Contracts and examples

A caller establishes the parameter types and every `requires` clause. The function establishes the return type and every `ensures` clause. Clauses are Boolean, conjoined and checked in source order. Later clauses may rely on earlier ones. Contracts can use pure terminating helpers. Cycles through contract evaluation are invalid. A failed precondition is a caller error. Use a variant for an expected business rejection.

**Stating a fact.** A property that relates two calls of a function cannot be a clause of that function, since a function may not stand in its own contract. State it as a function that returns `Bool`, has `ensures result` and gives the property as the result of its `when` rows, with the conditions it needs as `requires`:

```
fn charge_grows(t: Fair, shorter: Int, longer: Int) -> Bool
  requires 0 <= shorter and shorter <= longer
  ensures result
  when true => charge(t, shorter) <= charge(t, longer)
```

`prove` tries an induction for such a function when it reaches a recursive function. Name the recursive function itself in the fact. A fact stated only through a function that calls it usually stays open. To use the fact, name it where it is needed, as the guard of a row, `when charge_grows(t, a, b) => ...`, or as a conjunct of a Boolean result. A fact that is not proved leaves the program unresolved, like any other obligation. A fact whose body is a `match` or has a body under a row gets no induction.

A function without `ensures` promises its return type and the language's safety rules. Review its cases for any stronger behavior. A property intended to survive a rewrite belongs in a guarantee. A nonunique guarantee such as “any matching index” allows different implementations. Each implementation remains deterministic.

An `example` is a closed Boolean expression evaluated with contract checks. It must be defined and true. It constrains that concrete example. It cannot establish a general theorem. A program whose input conditions are contradictory must be diagnosed when established. Unknown input feasibility stays visible. Generated tests must distinguish no valid inputs from successful coverage.

## 5. Evidence and failure

Evidence attaches to a particular obligation and the definitions it depends on. A changed dependency invalidates derived evidence. The compiler reports coverage, safe operations, termination and individual guarantees separately.

| Evidence | Meaning |
|---|---|
| Proved | The verifier discharged this obligation for all admitted inputs under the recorded assumptions. |
| Checked on this call | The runtime evaluated this obligation successfully for these values. |
| Counterexample | A concrete, valid input reproduced a violation. Include arguments, the failed rule and the result if available. |
| Unresolved | No sufficient evidence. Report whether translation, proof search or execution reached its limit. |

Reject malformed programs and demonstrated definition errors. A proof failure alone is inconclusive. An unresolved program may run under observation when checks are executable. Check input types and preconditions before entering, guard selection and primitives during execution, then output type and guarantees before returning. A failed or incomplete required check produces a diagnostic and withholds the result. Resource exhaustion gives no semantic answer. The checked interpreter also checks the contracts of nested calls.

## 6. Effects and recovery

Version 0.1 expresses effects as ordinary returned decisions. Returning `Send(request)` performs no I/O. There is no `atomic` keyword in this draft. It would promise behavior the current runtime cannot enforce.

A stateful host must commit against the version read, re-evaluate after a conflict and durably retain request identity across retries. A stale worker must be unable to commit against a later version. A host must release a successful response only after the required commit. Decisions that may be delivered twice require receiver enforcement or reconciliation. A local proof cannot establish those external facts. The [transfer](programs.md#transfer) and [payment](programs.md#payment-recovery) examples specify their boundaries. The duties of a host are listed in [the host's part](host.md), with a simulation that keeps and breaks them.

## 7. Compiler design

1. Parse once. Resolve names and types. Preserve source spans on each clause, call and row. Keep record copies and patterns explicit until coverage checks are formed.
2. Build one typed representation of guards, results and contracts. Emit obligations for well-definedness, exactly one hit, caller preconditions, refinements, recursive progress and postconditions. Check every inferred fact. Never insert an unproved assertion as an assumption.
3. Translate the same representation to the verifier and to executable checks. Bind all guards before lowering rows to branches. Preserve short-circuit behavior within guards. Keep constructors distinct from ordinary integers.
4. Run closed examples and bounded generated cases. Filter candidates by the same input restrictions. Replay failures before reporting concrete evidence. Keep independent examples for defects in the shared specification itself.

The earlier prototype demonstrated the last two stages on a restricted subset. The local 0.1 implementation now runs the examples. It trusts its translator, verifier and runtime conversions. Its search adapter uses a private integer sentinel. The draft uses a tagged result. Its graph check enumerates subsets and stops above ten vertices. The draft promises neither a performance bound nor a production runtime.

## 8. Acceptance criteria

A future implementation must run every example in [the program gallery](programs.md) and reject the following cases for the stated reason.

| Change | Required observation |
|---|---|
| Make the two withdrawal guards include equality | A balance equal to the amount hits two rows. |
| Change both withdrawal guards to reject equality | Coverage still holds. The full-balance example fails. |
| Return an empty list for all sorts | Ordering still holds. Multiplicity fails on a singleton. |
| Change an advancing search cursor to itself | Progress cannot be proved. A repeated identical tail call demonstrates a cycle. |
| Add an all-wildcard payment row | Existing valid patterns overlap. |
| Access an empty list before checking its length | Invalid read even if another row would have returned safely. |
| Reorder siblings while keeping the same reachable set | The current reachability guarantee allows this. No ordering claim may appear. |

The next review should decide whether these rules are sufficient for reading a program without its helpers. The [design rationale](scope.md) records the costs and deferred choices.
