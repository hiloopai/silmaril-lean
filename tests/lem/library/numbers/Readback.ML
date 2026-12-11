(* Inspect the original proposition proved by the numerical replay. *)
fun numberClaim th =
  let
    val name = Thm_Name.print (Thm.get_name_hint th)
    val body = Readback.proposition th
  in
    if String.isSubstring "int32" name orelse String.isSubstring "int64" name then NONE
    else SOME (["isabelle", "claim"] @ Readback.qualified name @
      Readback.typ (fastype_of body) @ Readback.expr body)
  end

val _ = Readback.write (map_filter numberClaim proofs)
