fun schema name tm tac =
  let
    val body = proposition (prove (tm, tac))
    val _ = if aconv tm body then () else raise Fail "different proposition"
    val vars = ref []
    fun param a =
      let fun index i [] = (vars := !vars @ [a]; i)
            | index i (b::bs) = if a = b then i else index (i+1) bs
      in ["param", Int.toString (index 0 (!vars))] end
    fun typ a = if is_vartype a then param a else
      case dest_thy_type a of
        {Thy="min", Tyop="bool", Args=[]} => ["bool"]
      | {Thy="min", Tyop="fun", Args=[x,y]} => "arr" :: typ x @ typ y
      | {Thy="option", Tyop="option", Args=[x]} => "option" :: typ x
      | _ => raise Fail "unsupported schema type"
  in TextIO.output (out, row (["hol","claim",current_theory (),name] @
     typ (type_of body) @ exprWith typ [] body)) end
