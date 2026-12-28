// Probe only: which fact is missing. Not part of any translation.
lemma LawLargest(a: int, b: int, q: int) requires b > 0 && q * b <= a ensures q <= a / b
{
  if q > a / b {
    // Multiplying by a positive b keeps the order.
    assert (q - (a / b + 1)) * b >= 0;
  }
}
