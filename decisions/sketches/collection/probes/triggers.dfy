// Which translated shapes get a trigger from the backend. Each predicate is one use of all or
// any, translated by the table in the record. The backend warns on W1, W2, W3, W4, W12, W13
// and twice on W16, and the tool treats a warning as a failed run.
ghost function f(c: int): int { 0 - c }
// all(i in 0..n, i < m)
ghost predicate W1(n: int, m: int) { forall i: int :: 0 <= i < n ==> i < m }
// all(i in 0..len(xs) - 1, xs[i + 1] > 0)
ghost predicate W2(xs: seq<int>) { forall i: int :: 0 <= i < |xs| - 1 ==> xs[i + 1] > 0 }
// any(i in 0..n, i + i == m)
ghost predicate W3(n: int, m: int) { exists i: int :: 0 <= i < n && i + i == m }
// all(i in a..b, i != x)
ghost predicate W4(a: int, b: int, x: int) { forall i: int :: a <= i < b ==> i != x }
// all(x in xs, x > 0), index form
ghost predicate W5(xs: seq<int>) { forall k: int :: 0 <= k < |xs| ==> xs[k] > 0 }
// all(x in xs, x > 0), element form
ghost predicate W6(xs: seq<int>) { forall x: int :: x in xs ==> x > 0 }
// all(s in lo..hi, s in xs)
ghost predicate W7(xs: seq<int>, lo: int, hi: int) { forall s: int :: lo <= s < hi ==> s in xs }
// The record's sample: any(w in 0..n, all(c in 0..n, c == w or f(c) < f(w)))
ghost predicate W8(n: int) { exists w: int :: 0 <= w < n && (forall c: int :: 0 <= c < n ==> (c == w || f(c) < f(w))) }
// all(i in 0..len(xs), all(j in 0..i, xs[j] != xs[i]))
ghost predicate W9(xs: seq<int>) { forall i: int :: 0 <= i < |xs| ==> (forall j: int :: 0 <= j < i ==> xs[j] != xs[i]) }
// all(i in 1..len(xs), xs[i - 1] <= xs[i])
ghost predicate W10(xs: seq<int>) { forall i: int :: 1 <= i < |xs| ==> xs[i - 1] <= xs[i] }
// any(x in xs, x > 0), index form and element form
ghost predicate W11a(xs: seq<int>) { exists k: int :: 0 <= k < |xs| && xs[k] > 0 }
ghost predicate W11b(xs: seq<int>) { exists x: int :: x in xs && x > 0 }
// all(i in 0..n, i == 0 or i > 0)
ghost predicate W12(n: int) { forall i: int :: 0 <= i < n ==> (i == 0 || i > 0) }
// all(i in 0..len(xs), xs[len(xs) - 1 - i] > 0)
ghost predicate W13(xs: seq<int>) { forall i: int :: 0 <= i < |xs| ==> xs[|xs| - 1 - i] > 0 }
// any(c in 0..n, f(c) > 0)
ghost predicate W14(n: int) { exists c: int :: 0 <= c < n && f(c) > 0 }
// all(i in 0..n, all(j in 0..n, i == j or f(i) != f(j)))
ghost predicate W15(n: int) { forall i: int :: 0 <= i < n ==> (forall j: int :: 0 <= j < n ==> (i == j || f(i) != f(j))) }
// all(i in 0..n, any(j in 0..n, i + j == n))
ghost predicate W16(n: int) { forall i: int :: 0 <= i < n ==> (exists j: int :: 0 <= j < n && i + j == n) }
