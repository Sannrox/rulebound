// Isolates the arithmetic step that charge would need to promise result <= uncapped.
// q1 is the started hours of the whole stay, q0 those of the stay minus one day.
lemma ShiftQuotient(m: int) requires m > 1440 ensures (m - 1440 + 59) / 60 == (m + 59) / 60 - 24 {}
lemma Distribute(q: int, h: int) ensures (q - 24) * h == q * h - 24 * h {}
lemma Step(m: int, h: int, cap: int, rest: int)
  requires m > 1440 && h > 0 && cap <= 24 * h
  requires rest <= ((m - 1440 + 59) / 60) * h
  ensures cap + rest <= ((m + 59) / 60) * h
{}
// Probe only: the same step with the quotient fact stated.
lemma StepWithFact(m: int, h: int, cap: int, rest: int)
  requires m > 1440 && h > 0 && cap <= 24 * h
  requires rest <= ((m - 1440 + 59) / 60) * h
  ensures cap + rest <= ((m + 59) / 60) * h
{
  assert (m - 1440 + 59) / 60 == (m + 59) / 60 - 24;
}
// Products of two variables that the tariff proofs rely on.
lemma ZeroProduct(q: int, h: int) requires q >= 0 && h > 0 ensures (q * h == 0) == (q == 0) {}
lemma Monotone(p: int, q: int, h: int) requires 0 <= p <= q && h > 0 ensures p * h <= q * h {}
lemma MonotoneQuot(a: int, b: int, h: int) requires 0 <= a <= b && h > 0 ensures ((a + 59) / 60) * h <= ((b + 59) / 60) * h {}
