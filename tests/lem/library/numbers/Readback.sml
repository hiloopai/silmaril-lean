(* The first row is the saved, instantiated theorem. The second,
   where needed, preserves both free parameters of the printed goal. *)
fun writeClaim kind name t =
  TextIO.output (out, row (["hol", kind, current_theory (), name] @ typ (type_of t) @ expr [] t))

val proveAssertion = lem_assertion
fun lem_assertion name raw = let
  val _ = proveAssertion name raw
  val vars = free_vars raw
  val params = [``Numerator:rat->int``, ``Denominator:rat->int``]
  val projected = name = "rational_test28" orelse name = "rational_test29"
  val valid = if projected then
      length vars = 2 andalso List.all (fn x => List.exists (aconv x) vars) params
    else null vars
  val _ = if valid then () else raise Fail ("unexpected projection parameters for " ^ name)
  val body = proposition (DB.fetch (current_theory ()) name)
in
  if String.isSubstring "int32" name orelse String.isSubstring "int64" name then ()
  else (writeClaim "claim" name body;
        if projected then writeClaim "open" name (list_mk_abs (params, raw)) else ();
        TextIO.flushOut out)
end
