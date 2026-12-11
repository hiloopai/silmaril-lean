(* Only unconstrained HOL type variables may stand for arbitrary carriers. *)
fun schema th =
  let
    val body = Readback.proposition th
    val vars = Unsynchronized.ref ([] : indexname list)
    fun typ (TVar (v, ["HOL.type"])) =
          (if member (op =) (!vars) v then () else vars := !vars @ [v];
           ["param", string_of_int (find_index (fn x => x = v) (!vars))])
      | typ (Type ("Option.option", [a])) = "option" :: typ a
      | typ (Type ("fun", [a,b])) = "arr" :: typ a @ typ b
      | typ (Type ("HOL.bool", [])) = ["bool"]
      | typ _ = error "unsupported schema type or sort"
  in ["isabelle", "claim"] @ Readback.qualified (Thm_Name.print (Thm.get_name_hint th)) @
     typ (fastype_of body) @ Readback.exprWith typ body end
