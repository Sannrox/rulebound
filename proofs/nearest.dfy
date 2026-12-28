//@ function f_nearest(v_calls: seq<int>, v_d: T_Dir, v_at: int): (v_result: int)
//@ call f_nearest: NearestStep(v_calls, v_d, v_at)
//@ function f_any_ahead(v_calls: seq<int>, v_d: T_Dir, v_at: int): (v_result: bool)
//@ function f_no_closer(v_calls: seq<int>, v_d: T_Dir, v_at: int, v_f: int): (v_result: bool)
//@ function f_closer(v_d: T_Dir, v_a: int, v_b: int): (v_result: int)
//@ function f_ahead(v_d: T_Dir, v_at: int, v_f: int): (v_result: bool)
//@ function f_strictly(v_d: T_Dir, v_x: int, v_f: int): (v_result: bool)

// Proof hints for the nearest call ahead of a lift car. Every fact below is a checked
// lemma, nothing is assumed. The functions named above without a hint are the ones the
// lemmas read, so the companion goes stale when the signature of any of them changes.

// Every entry is a valid floor.
ghost predicate Floors(calls: seq<int>)
{
  forall i :: 0 <= i < |calls| ==> V_Floor(calls[i])
}

// With no call ahead, no call lies strictly before any floor f.
lemma NothingAheadNoCloser(calls: seq<int>, d: T_Dir, at: int, f: int)
  requires Floors(calls)
  requires !f_any_ahead(calls, d, at)
  ensures f_no_closer(calls, d, at, f)
  decreases |calls|
{
  if |calls| > 0 {
    NothingAheadNoCloser(calls[1..], d, at, f);
  }
}

// no_closer survives moving the stop from f to a floor g that is not past f.
lemma NoCloserNearer(calls: seq<int>, d: T_Dir, at: int, f: int, g: int)
  requires Floors(calls)
  requires f_no_closer(calls, d, at, f)
  requires !f_strictly(d, f, g)
  ensures f_no_closer(calls, d, at, g)
  decreases |calls|
{
  if |calls| > 0 {
    NoCloserNearer(calls[1..], d, at, f, g);
  }
}

// Establishes, row by row, what nearest needs about its tail to meet ahead and no_closer.
// Row 1 has an empty tail, so the head is the call ahead. Row 2 has nothing ahead in the
// tail. Row 4 picks through closer, which never moves past the nearest call of the tail.
lemma NearestStep(calls: seq<int>, d: T_Dir, at: int)
  requires Floors(calls)
  requires f_any_ahead(calls, d, at)
  ensures |calls| == 1 ==> f_ahead(d, at, calls[0])
  ensures |calls| > 1 && !f_any_ahead(calls[1..], d, at) ==> f_no_closer(calls[1..], d, at, calls[0])
  ensures |calls| > 1 ==> forall r :: V_Floor(r) && f_no_closer(calls[1..], d, at, r) ==>
    f_no_closer(calls[1..], d, at, f_closer(d, calls[0], r))
{
  if |calls| == 1 {
    assert !f_any_ahead(calls[1..], d, at);
  } else {
    if !f_any_ahead(calls[1..], d, at) {
      NothingAheadNoCloser(calls[1..], d, at, calls[0]);
    }
    forall r | V_Floor(r) && f_no_closer(calls[1..], d, at, r)
      ensures f_no_closer(calls[1..], d, at, f_closer(d, calls[0], r))
    {
      NoCloserNearer(calls[1..], d, at, r, f_closer(d, calls[0], r));
    }
  }
}
