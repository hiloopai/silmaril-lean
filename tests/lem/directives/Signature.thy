theory Signature
imports Lem_maybeAuxiliary
begin

ML_file "Readback.ML"

ML_val \<open>
let
  val thy = @{theory Lem_maybeAuxiliary}
  val ctxt = Proof_Context.init_global thy
  fun row fields = Readback.row (["isabelle", Context.theory_base_name thy] @ fields)
  fun scheme a =
    let val vars = Unsynchronized.ref ([] : indexname list)
        fun walk (TVar (v, ["HOL.type"])) =
              (if member (op =) (!vars) v then () else vars := !vars @ [v];
               ["param", string_of_int (find_index (fn x => x = v) (!vars))])
          | walk (Type ("fun", [x,y])) = "arr" :: walk x @ walk y
          | walk (Type ("Option.option", [x])) = "option" :: walk x
          | walk x = Readback.typ x
        val body = walk a
    in string_of_int (length (!vars)) :: body end
  fun resolve (token, inst) =
    let val (name, ty) = dest_Const (Syntax.read_term ctxt ("(" ^ token ^ " :: " ^ inst ^ ")"))
    in row (["term", token] @ Readback.qualified name @ Readback.typ ty @
            scheme (Sign.the_const_type thy name)) end
  val a = Syntax.read_typ ctxt "bool option"
  val (name, args) = dest_Type a
  val header = row (["type", "option"] @ Readback.qualified name @
                    [string_of_int (length args)] @ Readback.typ a)
  val rows = map resolve [
    ("Some", "bool => bool option"),
    ("None", "bool option"),
    ("case_option", "bool => (bool => bool) => bool option => bool"),
    ("map_option", "(bool => bool) => bool option => bool option"),
    ("Option.bind", "bool option => (bool => bool option) => bool option"),
    ("Not", "bool => bool"),
    ("id", "bool => bool"),
    ("HOL.eq", "bool => bool => bool"),
    ("HOL.eq", "bool option => bool option => bool")]
in File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "signature"))
     (String.concat (header :: rows))
end
\<close>
end
