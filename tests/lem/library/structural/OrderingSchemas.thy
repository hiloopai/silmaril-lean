lemma captured:
  "\<not> (\<forall>(f :: bool \<Rightarrow> bool \<Rightarrow> ordering) (g :: bool \<Rightarrow> bool \<Rightarrow> ordering) x z y.
   Lem_either.either_setElemCompare f g (Inl x) (Inl y) = f z y)"
proof
  assume h: "\<forall>(f :: bool \<Rightarrow> bool \<Rightarrow> ordering) (g :: bool \<Rightarrow> bool \<Rightarrow> ordering) x z y.
    Lem_either.either_setElemCompare f g (Inl x) (Inl y) = f z y"
  let ?f = "\<lambda>x y. if x then LT else GT"
  from h[rule_format, where f="?f" and g="?f" and x=True and z=False and y=True] show False by simp
qed

ML_val \<open>
  (* Abstract the actual variables of each installed simp theorem, including
     the two wildcard payloads. No new right-hand side is supplied. *)
  fun close th =
    let
      val ((_, [local_th]), ctxt) = Variable.import true [th] @{context}
      val tm = Readback.proposition local_th
      val (lhs, _) = HOLogic.dest_eq tm
      val (_, [f,g, _ $ x, _ $ y]) = strip_comb lhs
      fun all v p = HOLogic.all_const (fastype_of v) $ Term.lambda v p
      val goal = HOLogic.mk_Trueprop (fold_rev all [f,g,x,y] tm)
      val result = Goal.prove ctxt [] [] goal (fn {context, ...} => simp_tac context 1)
    in if Thm.prop_of result aconv goal then result else error "different closure" end

  fun export tm =
    let
      val vars = Unsynchronized.ref ([] : typ list)
      fun param v =
        (if member (op =) (!vars) v then () else vars := !vars @ [v];
         ["param", string_of_int (find_index (fn x => x = v) (!vars))])
      fun ty (v as TVar (_, ["HOL.type"])) = param v
        | ty (v as TFree (_, ["HOL.type"])) = param v
        | ty (Type ("fun", [a,b])) = "arr" :: ty a @ ty b
        | ty (Type ("Sum_Type.sum", [a,b])) = "sum" :: ty a @ ty b
        | ty t = Readback.typ t
      val xs = ty (fastype_of tm) @ Readback.exprWith ty tm
    in Readback.row (["params", string_of_int (length (!vars))] @ xs) end

  fun polymorphic th = export (Readback.proposition th)
  val original = @{thms Lem_either.either_setElemCompare.simps}
  val _ = if can polymorphic (hd original) then error "open term accepted" else ()
  val checked = map close original @ @{thms swapped collapsed scope outer inner}
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "polymorphic"))
    (String.concat (map polymorphic checked) ^
      "not " ^ export (HOLogic.dest_not (Readback.proposition @{thm captured})))
\<close>
