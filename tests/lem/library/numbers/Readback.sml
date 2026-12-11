(* The first row is the saved, instantiated theorem. The second,
   where needed, preserves both free parameters of the printed goal. *)
fun writeClaim kind name t =
  TextIO.output (out, row (["hol", kind, current_theory (), name] @ typ (type_of t) @ expr [] t))

val proveAssertion = lem_assertion
fun readAssertion name raw = let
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
  writeClaim "claim" name body;
  if projected then writeClaim "open" name (list_mk_abs (params, raw)) else ();
  TextIO.flushOut out
end

(* Inspect the principal type once per qualified constant in a numerical
   claim, independently of the ground type exported at each application. *)
val principals = TextIO.openOut (current_theory () ^ ".schemes")
val seen : (string * string) list ref = ref []

fun schemeFields a =
  if is_vartype a then
    (case dest_vartype a of
       "'a" => ["param","0"]
     | "'b" => ["param","1"]
     | _ => raise Fail "unexpected numerical scheme parameter")
  else let val {Thy,Tyop,Args} = dest_thy_type a
       in [Thy,Tyop,Int.toString (length Args)] @ List.concat (map schemeFields Args) end

fun principal t =
  if is_var t orelse aconv t boolSyntax.T orelse aconv t boolSyntax.F then ()
  else if is_abs t then principal (body t)
  else if is_comb t then (principal (rator t); principal (rand t))
  else let val {Thy,Name,...} = dest_thy_const t in
    if List.exists (fn k => k = (Thy,Name)) (!seen) then ()
    else let val decl = prim_mk_const {Thy=Thy,Name=Name} in
      TextIO.output (principals, row ([Thy,Name] @ schemeFields (type_of decl)));
      seen := (Thy,Name) :: (!seen)
    end
  end

fun lem_assertion name raw = (
  readAssertion name raw;
  principal raw;
  principal (proposition (DB.fetch (current_theory ()) name));
  TextIO.flushOut principals)
