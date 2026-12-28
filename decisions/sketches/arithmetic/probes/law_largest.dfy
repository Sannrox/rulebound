// The plain statement of "a / b is the largest q with q * b <= a", two variables.
lemma LawLargest(a: int, b: int, q: int) requires b > 0 && q * b <= a ensures q <= a / b {}
