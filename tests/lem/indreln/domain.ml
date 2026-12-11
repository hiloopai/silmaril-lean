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
