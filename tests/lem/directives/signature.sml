(* Run after the assertions in the generated auxiliary theory. *)
local
  val log = TextIO.openOut "signature"
  fun put fields = TextIO.output (log, row (["hol", current_theory ()] @ fields))
  fun scheme a =
    let val vars = ref []
        fun param a =
          let fun index i [] = (vars := !vars @ [a]; i)
                | index i (b::bs) = if a = b then i else index (i+1) bs
          in ["param", Int.toString (index 0 (!vars))] end
        fun walk a = if is_vartype a then param a else
          case dest_thy_type a of
            {Thy="min", Tyop="fun", Args=[x,y]} => "arr" :: walk x @ walk y
          | {Thy="option", Tyop="option", Args=[x]} => "option" :: walk x
          | _ => typ a
        val body = walk a
    in Int.toString (length (!vars)) :: body end
  fun resolve (token, inst) =
    let val tm = Parse.Term [QUOTE ("(" ^ token ^ " : " ^ inst ^ ")")]
        val {Thy, Name, Ty} = dest_thy_const tm
        val decl = type_of (prim_mk_const {Thy=Thy, Name=Name})
    in put (["term", token, Thy, Name] @ typ Ty @ scheme decl) end
  val a = Parse.Type [QUOTE ":bool option"]
  val {Thy, Tyop, Args} = dest_thy_type a
in
  val _ = put (["type", "option", Thy, Tyop, Int.toString (length Args)] @ typ a)
  val _ = List.app resolve [
    ("SOME", "bool -> bool option"),
    ("NONE", "bool option"),
    ("option_CASE", "bool option -> bool -> (bool -> bool) -> bool"),
    ("IS_SOME", "bool option -> bool"),
    ("IS_NONE", "bool option -> bool"),
    ("OPTION_MAP", "(bool -> bool) -> bool option -> bool option"),
    ("OPTION_BIND", "bool option -> (bool -> bool option) -> bool option"),
    ("$~", "bool -> bool"),
    ("I", "bool -> bool"),
    ("$=", "bool -> bool -> bool"),
    ("$=", "bool option -> bool option -> bool")]
  val _ = TextIO.closeOut log
end
