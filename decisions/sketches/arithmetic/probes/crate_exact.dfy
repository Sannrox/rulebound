// Generated proof obligations, no assumptions. /*#0*/
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

datatype T_Shipment = C_Shipment(d_layers: int, d_items_per_layer: int, d_crates: int, d_capacity: int)
datatype T_Packing = C_Packing(d_per_crate: int, d_packed: int, d_capped: bool)
datatype T_Plan = C_Pack(a_Pack_0: T_Packing) | C_Reroute
/*@Layers*/ /*#1*/ ghost predicate V_Layers(v_self: int)
{
  ((v_self > 0) && (v_self <= 30))
}
/*@ItemsPerLayer*/ /*#2*/ ghost predicate V_ItemsPerLayer(v_self: int)
{
  ((v_self > 0) && (v_self <= 8))
}
/*@Crates*/ /*#3*/ ghost predicate V_Crates(v_self: int)
{
  ((v_self > 0) && (v_self <= 4))
}
/*@Capacity*/ /*#4*/ ghost predicate V_Capacity(v_self: int)
{
  (v_self > 0)
}
/*@Items*/ /*#5*/ ghost predicate V_Items(v_self: int)
{
  (v_self >= 0)
}
/*@Shipment*/ /*#6*/ ghost predicate V_Shipment(v: T_Shipment)
{
  V_Layers(v.d_layers) && V_ItemsPerLayer(v.d_items_per_layer) && V_Crates(v.d_crates) && V_Capacity(v.d_capacity)
}
/*@Packing*/ /*#7*/ ghost predicate V_Packing(v: T_Packing)
{
  V_Items(v.d_per_crate) && V_Items(v.d_packed)
}
/*@Plan*/ /*#8*/ ghost predicate V_Plan(v: T_Plan)
{
  (v.C_Pack? ==> V_Packing(v.a_Pack_0))
}
/*@main*/ /*#9*/  ghost function f_main(v_s: T_Shipment): (v_result: T_Plan)
  /*#10*/ requires V_Shipment(v_s)
  /*#11*/ ensures V_Plan(v_result)
  /*#12*/ ensures ((v_result == (var c1 := C_Reroute; assert V_Plan(c1); /*#13*/ c1)) == (f_loadable(v_s) < v_s.d_crates))
  /*#14*/ ensures f_fits_shipment(v_s, v_result)
{
  var g0 := (f_loadable(v_s) < v_s.d_crates); /*#15*/
  var g1 := (f_loadable(v_s) >= v_s.d_crates); /*#17*/
  assert g0 || g1; /*#20*/
  assert !(g0 && g1); /*#21*/
  if g0 then (var c2 := C_Reroute; assert V_Plan(c2); /*#16*/ c2) else
  (var c4 := C_Pack((var c3 := C_Packing((var d1 := v_s.d_crates; assert d1 > 0; /*#new divisor is positive*/ (f_loadable(v_s) / d1)), f_loadable(v_s), ((v_s.d_layers * v_s.d_items_per_layer) > v_s.d_capacity)); assert V_Packing(c3); /*#18*/ c3)); assert V_Plan(c4); /*#19*/ c4)
}
/*@fits_shipment*/ /*#22*/  ghost function f_fits_shipment(v_s: T_Shipment, v_p: T_Plan): (v_result: bool)
  /*#23*/ requires V_Shipment(v_s)
  /*#24*/ requires V_Plan(v_p)
{
  var s0 := v_p; /*#25*/
  var g0 := s0.C_Reroute?; /*#26*/
  var g1 := s0.C_Pack?; /*#27*/
  assert g0 || g1; /*#28*/
  assert !(g0 && g1); /*#29*/
  if g0 then true else
  (var v_k := s0.a_Pack_0; ((((((v_k.d_packed <= v_s.d_capacity) && (v_k.d_capped == ((v_s.d_layers * v_s.d_items_per_layer) > v_s.d_capacity))) && (v_k.d_capped ==> (v_k.d_packed == v_s.d_capacity))) && ((!v_k.d_capped) ==> (v_k.d_packed == (v_s.d_layers * v_s.d_items_per_layer)))) && true) && (v_k.d_per_crate == (var d2 := v_s.d_crates; assert d2 > 0; /*#new divisor is positive*/ (v_k.d_packed / d2)))))
}
/*@loadable*/ /*#30*/  ghost function f_loadable(v_s: T_Shipment): (v_result: int)
  /*#31*/ requires V_Shipment(v_s)
  /*#32*/ ensures (v_result > 0)
  /*#33*/ ensures (v_result <= v_s.d_capacity)
{
  var g0 := ((v_s.d_layers * v_s.d_items_per_layer) > v_s.d_capacity); /*#34*/
  var g1 := ((v_s.d_layers * v_s.d_items_per_layer) <= v_s.d_capacity); /*#35*/
  assert g0 || g1; /*#36*/
  assert !(g0 && g1); /*#37*/
  if g0 then v_s.d_capacity else
  (v_s.d_layers * v_s.d_items_per_layer)
}
