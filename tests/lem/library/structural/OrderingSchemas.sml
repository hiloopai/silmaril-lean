(* Keep the entire stored case tree with the original quantifiers. *)
fun export tm =
  let
    val vars = ref []
    fun param a =
      let fun index i [] = (vars := !vars @ [a]; i)
            | index i (b::bs) = if a = b then i else index (i+1) bs
      in ["param", Int.toString (index 0 (!vars))] end
    fun ty a = if is_vartype a then param a else
      case dest_thy_type a of
        {Thy="min", Tyop="fun", Args=[x,y]} => "arr" :: ty x @ ty y
      | {Thy="sum", Tyop="sum", Args=[x,y]} => "sum" :: ty x @ ty y
      | {Thy="pair", Tyop="prod", Args=[x,y]} => "prod" :: ty x @ ty y
      | _ => typ a
    val xs = ty (type_of tm) @ exprWith ty [] tm
  in row (["params", Int.toString (length (!vars))] @ xs) end

fun polymorphic th = export (proposition th)
fun checkSchema tm =
  let val th = prove (tm, simp [either_setElemCompare_def])
  in if aconv tm (proposition th) then th else raise Fail "different control" end

val original = either_setElemCompare_def
val controls = map checkSchema [CONTROLS]
val _ = if can polymorphic (SPEC_ALL original) then raise Fail "open term accepted" else ()
val output = TextIO.openOut "polymorphic"
val _ = List.app (fn th => TextIO.output (output, polymorphic th)) (original :: controls)
val captured = ``!(f:bool -> bool -> ordering) (g:bool -> bool -> ordering) x z y.
  lem_either$either_setElemCompare f g (INL x) (INL y) = f z y``
val choose = ``\(x:bool) (y:bool). if x then LESS else GREATER``
val counter = prove (boolSyntax.mk_neg captured, DISCH_TAC >>
  POP_ASSUM (MP_TAC o SPECL [choose, choose, boolSyntax.T, boolSyntax.F, boolSyntax.T]) >>
  simp [either_setElemCompare_def])
val rejected = boolSyntax.dest_neg (proposition counter)
val _ = if aconv captured rejected then TextIO.output (output, "not " ^ export rejected)
        else raise Fail "different negation"
val _ = TextIO.closeOut output
