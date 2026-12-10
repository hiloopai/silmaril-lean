theory Observe imports ClientAuxiliary begin

lemma order_test: "addbits_i True False [] = [True, False]"
  by (simp add: addbits_i_def)

ML_val \<open>
  fun typ (Type ("HOL.bool", [])) = ["bool"]
    | typ (Type ("Nat.nat", [])) = ["nat"]
    | typ (Type ("List.list", [a])) = "list" :: typ a
    | typ (Type ("Product_Type.prod", [a,b])) = "prod" :: typ a @ typ b
    | typ (Type ("fun", [a,b])) = "arr" :: typ a @ typ b
    | typ _ = error "unsupported type"

  fun qualified name = (case Long_Name.explode name of
      theory :: x :: xs => [theory, Long_Name.implode (x :: xs)]
    | _ => error "unqualified name")

  fun expr (Const ("HOL.True", Type ("HOL.bool", []))) = ["true"]
    | expr (Const ("HOL.False", Type ("HOL.bool", []))) = ["false"]
    | expr (Const (name, a)) = "const" :: qualified name @ typ a
    | expr (Abs (_, a, b)) = "abs" :: typ a @ expr b
    | expr (Bound i) = ["bound", string_of_int i]
    | expr (f $ x) = "app" :: expr f @ expr x
    | expr _ = error "free or schematic variable"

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

  fun claim th =
    let
      (* Lem may use the normalization oracle. Reprove the stored proposition. *)
      val goal = Thm.prop_of th
      val proof = Goal.prove @{context} [] [] goal
        (fn {context, ...} => simp_tac (Simplifier.add_simp @{thm keepbit_def} context) 1)
      val _ = if Thm.prop_of proof aconv goal then () else error "different proposition"
      val body = proposition proof
    in ["isabelle", "claim"] @ qualified (Thm_Name.print (Thm.get_name_hint th)) @ typ (fastype_of body) @ expr body end

  fun row fields =
    if exists (fn s => s = "" orelse exists Char.isSpace (String.explode s)) fields
    then error "invalid field" else space_implode " " fields ^ "\n"

  val _ = proposition @{thm order_test}
  val rows = [definition @{thm Client.addbits_i_def}, definition @{thm Client.keepbit_def},
              claim @{thm ClientAuxiliary.keep}]
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "readback"))
    (String.concat (map row rows))
\<close>
end
