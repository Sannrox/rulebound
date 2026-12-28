// The two-variable facts that the helper and operator comparison needs. Plain statements.
lemma RemShift(a: int, b: int) requires a >= b && b > 0 ensures (a - b) % b == a % b {}
lemma QuotShift(a: int, b: int) requires a >= b && b > 0 ensures (a - b) / b == a / b - 1 {}
lemma QuotShiftBounded(a: int, b: int) requires a >= b && 0 < b <= 4 ensures (a - b) / b == a / b - 1 {}
// The same with a literal divisor.
lemma RemShiftLit(a: int) requires a >= 400 ensures (a - 400) % 400 == a % 400 {}
lemma QuotShiftLit(a: int) requires a >= 60 ensures (a - 60) / 60 == a / 60 - 1 {}
