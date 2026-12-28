// A quantifier whose test calls a recursive function, under an equivalence. A1 states the
// equivalence between the recursive helper and its all form and fails. A3 states the two
// directions separately and proves. A4 names the test and fails. The cause was not established.
ghost function count(ballots: seq<int>, c: int): int
  decreases |ballots|
{
  if |ballots| == 0 then 0 else
  if ballots[0] == c then 1 + count(ballots[1..], c) else
  count(ballots[1..], c)
}
ghost function beats_rest(ballots: seq<int>, w: int, k: int): bool
  requires k >= 0
  decreases k
{
  if k == 0 then true else
  (k - 1 == w || count(ballots, k - 1) < count(ballots, w)) && beats_rest(ballots, w, k - 1)
}
lemma {:induction false} A1(ballots: seq<int>, w: int, k: int)
  requires k >= 0
  ensures beats_rest(ballots, w, k) <==>
    (forall c: int :: 0 <= c < k ==> (c == w || count(ballots, c) < count(ballots, w)))
  decreases k
{
  if k > 0 { A1(ballots, w, k - 1); }
}
lemma {:induction false} A3(ballots: seq<int>, w: int, k: int)
  requires k >= 0
  ensures beats_rest(ballots, w, k) ==>
    (forall c: int :: 0 <= c < k ==> (c == w || count(ballots, c) < count(ballots, w)))
  ensures (forall c: int :: 0 <= c < k ==> (c == w || count(ballots, c) < count(ballots, w))) ==> beats_rest(ballots, w, k)
  decreases k
{
  if k > 0 { A3(ballots, w, k - 1); }
}
ghost predicate beats_at(ballots: seq<int>, w: int, c: int)
{
  c == w || count(ballots, c) < count(ballots, w)
}
lemma {:induction false} A4(ballots: seq<int>, w: int, k: int)
  requires k >= 0
  ensures beats_rest(ballots, w, k) <==> (forall c: int :: 0 <= c < k ==> beats_at(ballots, w, c))
  decreases k
{
  if k > 0 { A4(ballots, w, k - 1); }
}
