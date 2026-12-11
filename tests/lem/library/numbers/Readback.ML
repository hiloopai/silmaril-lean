(* Inspect the original proposition proved by the numerical replay. *)
fun numberClaim th =
  let
    val name = Thm_Name.print (Thm.get_name_hint th)
    val body = Readback.proposition th
  in
    ["isabelle", "claim"] @ Readback.qualified name @
      Readback.typ (fastype_of body) @ Readback.expr body
  end

val _ = Readback.write (map numberClaim proofs)
