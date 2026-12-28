// Is the pair of inequalities in fits_shipment the same statement as per_crate == packed / crates?
lemma ExactGivesInequalities(c: int, q: int, p: int)
  requires c > 0 && q == p / c
  ensures c * q <= p && p < c * (q + 1)
{}
lemma InequalitiesGiveExact(c: int, q: int, p: int)
  requires c > 0 && c * q <= p && p < c * (q + 1)
  ensures q == p / c
{}
// The same with the bounds of the Crates type.
lemma InequalitiesGiveExactBounded(c: int, q: int, p: int)
  requires 0 < c <= 4 && c * q <= p && p < c * (q + 1)
  ensures q == p / c
{}
