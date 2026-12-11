open Caml_typedef

let () =
  let v = VN_op (ON_infix IO_equal) in
  let ts = TS_forall (TE_arrow (TE_any, TE_any)) in
  let eb, name = EB_vn (v, ts), Name_vn v in
  let leaf = JdomEB_value_name_witness (v, ts) in
  let cons e ns w = JdomE_cons_witness (ns, e, EB_tv, Name_tv, w, JdomEB_type_param_witness) in
  let one child = JdomE_cons_witness ([], [], eb, name, JdomE_empty_witness, child) in
  assert (jdomEBcheck leaf = Some (eb, name));
  assert (jdomE_check (cons [eb] [name] (one leaf)) = Some ([EB_tv; eb], [Name_tv; name]));
  assert (jdomE_check (one JdomEB_type_param_witness) = None);
  assert (jdomE_check (cons [] [] (one leaf)) = None)

let () =
  let x = TP_var (TV_ident "x") in
  let kind ps n = jTtps_kind_check (JTtps_kind_kind_witness (ps, n)) in
  assert (kind [x] 1 = Some (TPS_nary [x], 1));
  assert (kind [x; x] 2 = None);
  assert (kind [x] 0 = None);
  let w = Jidx_bound_found_witness [] in
  let later n = jidx_bound_check (Jidx_bound_skip2_witness ([EB_tv], n, w)) in
  assert (later 0 = Some ([EB_tv; EB_tv], 1));
  assert (later 1 = None);
  assert (jidx_bound_check
    (Jidx_bound_skip1_witness ([EB_tv], EB_tv, 0, Name_tv, w, JdomEB_type_param_witness)) = None)
