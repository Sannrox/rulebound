// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

/*@Word*/ /*#1*/ ghost predicate V_Word(v_self: int)
{
  (v_self > 0)
}
/*@Line*/ /*#2*/ ghost predicate V_Line(v_self: seq<int>)
{
  (forall i1: int :: 0 <= i1 < |v_self| ==> V_Word(v_self[i1])) && (|v_self| > 0)
}
/*@width*/ /*#4*/  ghost function f_width(v_line: seq<int>): (v_result: int)
  /*#5*/ requires (forall i2: int :: 0 <= i2 < |v_line| ==> V_Word(v_line[i2]))
  /*#6*/ ensures (v_result >= 0)
  /*#7*/ ensures ((|v_line| > 0) ==> (v_result >= v_line[0]))
  /*#3*/ decreases |v_line|
{
  assert |v_line| > 0 ==> V_Word(v_line[0]); /*#11*/
  var g0 := (|v_line| == 0); /*#8*/
  var g1 := (|v_line| == 1); /*#9*/
  var g2 := (|v_line| > 1); /*#10*/
  assert g0 || g1 || g2; /*#12*/
  assert !(g0 && g1); /*#13*/
  assert !(g0 && g2); /*#14*/
  assert !(g1 && g2); /*#15*/
  assert |v_line| > 0 ==> v_line == [v_line[0]] + v_line[1..]; /*#16*/
  if g0 then 0 else
  if g1 then v_line[0] else
  ((v_line[0] + 1) + f_width(v_line[1..]))
}
/*@flatten*/ /*#27*/  ghost function f_flatten(v_lines: seq<seq<int>>): (v_result: seq<int>)
  /*#28*/ requires (forall i4: int :: 0 <= i4 < |v_lines| ==> V_Line(v_lines[i4]))
  /*#29*/ ensures (forall i5: int :: 0 <= i5 < |v_result| ==> V_Word(v_result[i5]))
  /*#26*/ decreases |v_lines|
{
  assert |v_lines| > 0 ==> V_Line(v_lines[0]); /*#32*/
  var g0 := (|v_lines| == 0); /*#30*/
  var g1 := (|v_lines| > 0); /*#31*/
  assert g0 || g1; /*#33*/
  assert !(g0 && g1); /*#34*/
  assert |v_lines| > 0 ==> v_lines == [v_lines[0]] + v_lines[1..]; /*#35*/
  if g0 then (var nil6: seq<int> := []; nil6) else
  (v_lines[0] + f_flatten(v_lines[1..]))
}
/*@greedy*/ /*#46*/  ghost function f_greedy(v_lines: seq<seq<int>>, v_w: int): (v_result: bool)
  /*#47*/ requires (forall i8: int :: 0 <= i8 < |v_lines| ==> V_Line(v_lines[i8]))
{
  assert |v_lines| > 0 ==> V_Line(v_lines[0]); /*#50*/
  var g0 := true; /*#48*/
  assert g0; /*#51*/
  (forall v_i: int :: 0 <= v_i < |v_lines| ==> ((v_i == 0) || ((|(var c1 := v_lines[v_i]; assert V_Line(c1); c1)| > 0) && (((f_width((var c2 := v_lines[(v_i - 1)]; assert V_Line(c2); c2)) + 1) + (var c3 := v_lines[v_i]; assert V_Line(c3); c3)[0]) > v_w))))
}
/*@main*/ /*#54*/  ghost function f_main(v_words: seq<int>, v_w: int): (v_result: seq<seq<int>>)
  /*#55*/ requires (forall i9: int :: 0 <= i9 < |v_words| ==> V_Word(v_words[i9]))
  /*#56*/ requires V_Word(v_w)
  /*#57*/ requires (forall k1: int :: 0 <= k1 < |v_words| ==> ((var c4 := v_words[k1]; assert V_Word(c4); c4) <= v_w))
  /*#58*/ ensures (forall i10: int :: 0 <= i10 < |v_result| ==> V_Line(v_result[i10]))
  /*#59*/ ensures (f_flatten(v_result) == v_words)
  /*#60*/ ensures (forall k2: int :: 0 <= k2 < |v_result| ==> (f_width((var c5 := v_result[k2]; assert V_Line(c5); c5)) <= v_w))
  /*#61*/ ensures f_greedy(v_result, v_w)
{
  assert |v_words| > 0 ==> V_Word(v_words[0]); /*#64*/
  var g0 := (|v_words| == 0); /*#62*/
  var g1 := (|v_words| > 0); /*#63*/
  assert g0 || g1; /*#65*/
  assert !(g0 && g1); /*#66*/
  assert |v_words| > 0 ==> v_words == [v_words[0]] + v_words[1..]; /*#67*/
  if g0 then (var nil11: seq<seq<int>> := []; nil11) else
  f_wrap(v_words[1..], [v_words[0]], v_w)
}
/*@wrap*/ /*#69*/  ghost function f_wrap(v_words: seq<int>, v_current: seq<int>, v_w: int): (v_result: seq<seq<int>>)
  /*#70*/ requires (forall i12: int :: 0 <= i12 < |v_words| ==> V_Word(v_words[i12]))
  /*#71*/ requires V_Line(v_current)
  /*#72*/ requires V_Word(v_w)
  /*#73*/ requires (forall k3: int :: 0 <= k3 < |v_words| ==> ((var c6 := v_words[k3]; assert V_Word(c6); c6) <= v_w))
  /*#74*/ requires (f_width(v_current) <= v_w)
  /*#75*/ ensures (forall i13: int :: 0 <= i13 < |v_result| ==> V_Line(v_result[i13]))
  /*#76*/ ensures (|v_result| > 0)
  /*#77*/ ensures (f_flatten(v_result) == (v_current + v_words))
  /*#78*/ ensures (forall k4: int :: 0 <= k4 < |v_result| ==> (f_width((var c7 := v_result[k4]; assert V_Line(c7); c7)) <= v_w))
  /*#79*/ ensures f_greedy(v_result, v_w)
  /*#68*/ decreases |v_words|
{
  assert |v_words| > 0 ==> V_Word(v_words[0]); /*#83*/
  var g0 := (|v_words| == 0); /*#80*/
  var g1 := ((|v_words| > 0) && (((f_width(v_current) + 1) + v_words[0]) <= v_w)); /*#81*/
  var g2 := ((|v_words| > 0) && (((f_width(v_current) + 1) + v_words[0]) > v_w)); /*#82*/
  assert g0 || g1 || g2; /*#84*/
  assert !(g0 && g1); /*#85*/
  assert !(g0 && g2); /*#86*/
  assert !(g1 && g2); /*#87*/
  assert |v_words| > 0 ==> v_words == [v_words[0]] + v_words[1..]; /*#88*/
  if g0 then [v_current] else
  if g1 then f_wrap(v_words[1..], f_push(v_current, v_words[0]), v_w) else
  ([v_current] + f_wrap(v_words[1..], [v_words[0]], v_w))
}
/*@push*/ /*#90*/ /*#89*/ ghost function f_push(v_line: seq<int>, v_x: int): (v_result: seq<int>)
  /*#91*/ requires V_Line(v_line)
  /*#92*/ requires V_Word(v_x)
  /*#93*/ ensures V_Line(v_result)
  /*#94*/ ensures (v_result == (v_line + [v_x]))
  /*#95*/ ensures (f_width(v_result) == ((f_width(v_line) + 1) + v_x))
{
  var g0 := (|v_line| == 1); /*#96*/
  var g1 := (|v_line| > 1); /*#97*/
  assert g0 || g1; /*#98*/
  assert !(g0 && g1); /*#99*/
  if g0 then (v_line + [v_x]) else
  ([v_line[0]] + f_push(v_line[1..], v_x))
}
