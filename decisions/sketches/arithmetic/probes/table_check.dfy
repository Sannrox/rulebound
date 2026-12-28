// Check of the table "Negative and zero cases" in decisions/arithmetic.md against the backend.
// Lemmas named Row*, Law*, Lit*, GuardOk and RequiresOk must verify. Lemmas named Fault* must each be
// rejected. LawLargest and LawLargestAll are true but the backend does not prove them as stated.
// Expressions are parenthesized the way the tool emits them: unary minus becomes `(-7)`.

ghost function Min(a: int, b: int): int { if a <= b then a else b }
ghost function Max(a: int, b: int): int { if a >= b then a else b }

lemma Row1() ensures (7 / 2) == 3 && (7 % 2) == 1 {}
lemma Row2() ensures ((-7) / 2) == -4 && ((-7) % 2) == 1 {}
lemma Row3() ensures (-(7 / 2)) == -3 {}
lemma Row4() ensures ((-6) / 2) == -3 && ((-6) % 2) == 0 {}
lemma Row5() ensures ((-1) / 2) == -1 && ((-1) % 2) == 1 {}
lemma Row6() ensures (0 / 5) == 0 && (0 % 5) == 0 {}
lemma Row9() ensures (0 * (-3)) == 0 && ((-2) * 3) == -6 && ((-2) * (-3)) == 6 {}
lemma Row10() ensures (2 * (-3)) == -6 {}
lemma Row11() ensures Min(-1, 0) == -1 && Max(-1, 0) == 0 && Min(4, 4) == 4 {}

// Row 12 and the three laws asked for, for every a and every b > 0.
lemma Row12(a: int, b: int) requires b > 0 ensures a == (a / b) * b + a % b {}
lemma LawRange(a: int, b: int) requires b > 0 ensures 0 <= a % b < b {}
lemma LawLower(a: int, b: int) requires b > 0 ensures (a / b) * b <= a {}
lemma LawLargest(a: int, b: int, q: int) requires b > 0 && q * b <= a ensures q <= a / b {}
lemma LawLargestAll(a: int, b: int) requires b > 0 ensures forall q: int :: q * b <= a ==> q <= a / b {}
// `%` as the record defines it.
lemma LawRemainder(a: int, b: int) requires b > 0 ensures a % b == a - (a / b) * b {}
// Rounding up, as the record writes it.
lemma LawCeil(a: int, b: int) requires b > 0 ensures ((a + b - 1) / b) * b >= a && ((a + b - 1) / b - 1) * b < a {}

// The same laws with a literal divisor, for comparison with the two-variable forms.
lemma LitLargest(a: int, q: int) requires q * 60 <= a ensures q <= a / 60 {}
lemma LitCeil(a: int) ensures ((a + 59) / 60) * 60 >= a && ((a + 59) / 60 - 1) * 60 < a {}
// The translation binds the divisor before asserting it. A bound literal stays a literal.
lemma LitBound(a: int) ensures (var d1 := 60; assert d1 > 0; (a / d1)) == a / 60 {}

// Row 7: division by zero. The backend rejects these by itself.
lemma Fault7a() { var x := 7 / 0; }
lemma Fault7b() { var x := 7 % 0; }
lemma Fault7c() { var x := 0 / 0; }
// A divisor about which nothing is known, plain and in the translated form.
lemma Fault7d(a: int, b: int) { var x := a / b; }
lemma Fault7e(a: int, b: int) { var x := (var d1 := b; assert d1 > 0; (a / d1)); }
// Knowing only b != 0 satisfies the backend but not the proposal.
lemma Fault7f(a: int, b: int) requires b != 0 { var x := (var d1 := b; assert d1 > 0; (a % d1)); }

// Row 8: a negative divisor. The backend accepts it and gives the nonnegative remainder,
// so only the translated assertion rejects it.
lemma Row8Native() ensures (7 / (-2)) == -3 && (7 % (-2)) == 1 {}
lemma Fault8a() { var x := (var d1 := (-2); assert d1 > 0; (7 / d1)); }
lemma Fault8b() { var x := (var d1 := (-2); assert d1 > 0; (7 % d1)); }

// The guards the record allows do establish the fact.
lemma GuardOk(a: int, b: int) { var x := (b > 0) && ((var d1 := b; assert d1 > 0; (a / d1)) == 0); }
lemma RequiresOk(a: int, b: int) requires b > 0 { var x := (var d1 := b; assert d1 > 0; (a / d1)); }

// Controls: the answers of the rule that rounds toward zero must be rejected.
lemma FaultTowardZero() ensures ((-7) / 2) == -3 {}
lemma FaultSignedRemainder() ensures ((-7) % 2) == -1 {}
