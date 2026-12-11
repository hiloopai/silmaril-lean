structure Readback = struct
  fun wordBits (Type ("Numeral_Type.num1", [])) = 1
    | wordBits (Type ("Numeral_Type.bit0", [a])) = 2 * wordBits a
    | wordBits _ = error "unsupported word index"

  fun typ (Type ("HOL.bool", [])) = ["bool"]
    | typ (Type ("Nat.nat", [])) = ["nat"]
    | typ (Type ("Int.int", [])) = ["int"]
    | typ (Type ("Word.word", [a])) =
        (case wordBits a of 32 => ["word32"] | 64 => ["word64"] | _ => error "unsupported word width")
    | typ (Type ("Rat.rat", [])) = ["rat"]
    | typ (Type ("Real.real", [])) = ["real"]
    | typ (Type ("String.char", [])) = ["char"]
    | typ (Type ("Num.num", [])) = ["num"]
    | typ (Type ("Option.option", [a])) = "option" :: typ a
    | typ (Type ("Lem_basic_classes.ordering", [])) = ["ordering"]
    | typ (Type ("List.list", [a])) = "list" :: typ a
    | typ (Type ("Sum_Type.sum", [a,b])) = "sum" :: typ a @ typ b
    | typ (Type ("Product_Type.prod", [a,b])) = "prod" :: typ a @ typ b
    | typ (Type ("fun", [a,b])) = "arr" :: typ a @ typ b
    | typ _ = error "unsupported type"

  fun qualified name = (case Long_Name.explode name of
      theory :: x :: xs => [theory, Long_Name.implode (x :: xs)]
    | _ => error "unqualified name")

  fun exprWith typ (Const ("HOL.True", Type ("HOL.bool", []))) = ["true"]
    | exprWith typ (Const ("HOL.False", Type ("HOL.bool", []))) = ["false"]
    | exprWith typ (Const (name, a)) = "const" :: qualified name @ typ a
    | exprWith typ (Abs (_, a, b)) = "abs" :: typ a @ exprWith typ b
    | exprWith typ (Bound i) = ["bound", string_of_int i]
    | exprWith typ (f $ x) = "app" :: exprWith typ f @ exprWith typ x
    | exprWith typ _ = error "free or schematic variable"

  val expr = exprWith typ

  fun proposition th =
    if null (Thm_Deps.all_oracles [th]) andalso null (Thm.hyps_of th) andalso
       null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
    then HOLogic.dest_Trueprop (Thm.prop_of th)
    else error "unexpected theorem dependencies"

  fun definition th =
    let
      val (lhs, rhs) = HOLogic.dest_eq (proposition th)
      val (name, a) = dest_Const lhs
    in ["isabelle", "def"] @ qualified name @ typ a @ expr rhs end

  fun claim ctxt simps th =
    let
      (* Lem may use the normalization oracle. Reprove the stored proposition. *)
      val goal = Thm.prop_of th
      val proof = Goal.prove ctxt [] [] goal
        (fn {context, ...} => simp_tac (fold Simplifier.add_simp simps context) 1)
      val _ = if Thm.prop_of proof aconv goal then () else error "different proposition"
      val body = proposition proof
    in ["isabelle", "claim"] @ qualified (Thm_Name.print (Thm.get_name_hint th)) @ typ (fastype_of body) @ expr body end

  fun row fields =
    if exists (fn s => s = "" orelse exists Char.isSpace (String.explode s)) fields
    then error "invalid field" else space_implode " " fields ^ "\n"

  fun write rows = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "readback"))
    (String.concat (map row rows))
end
