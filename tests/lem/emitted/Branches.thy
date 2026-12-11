theory Branches
  imports Lem_boolAuxiliary Lem_basic_classesAuxiliary Lem_maybeAuxiliary
begin

ML_file "Readback.ML"

lemma option_equations:
  fixes d x :: bool and f :: "bool \<Rightarrow> bool" and k :: "bool \<Rightarrow> bool option"
  shows "Fun.id x = x"
    "case_option d f None = d"
    "case_option d f (Some x) = f x"
    "map_option f None = None"
    "map_option f (Some x) = Some (f x)"
    "Option.bind None k = None"
    "Option.bind (Some x) k = k x"
  by simp_all

lemma ordering_equations:
  fixes l m g :: bool
  shows "case_ordering l m g LT = l"
    "case_ordering l m g EQ = m"
    "case_ordering l m g GT = g"
    "ordering_cases LT l m g = l"
    "ordering_cases EQ l m g = m"
    "ordering_cases GT l m g = g"
  by (simp_all add: ordering_cases_def)

ML_val \<open>
  fun branch th =
    let
      val tm = Readback.proposition th
      val (l, r) = HOLogic.dest_eq tm
      fun named n = map Var (filter (fn ((name, _), _) => name = n) (Term.add_vars tm []))
      val vs = maps named ["x", "d", "f", "k", "l", "m", "g"]
      val close = fold_rev Term.lambda vs
      val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (close l, close r))
      val proof = Goal.prove @{context} [] [] goal
        (fn {context, ...} => simp_tac (fold Simplifier.add_simp [@{thm fun_eq_iff}, th] context) 1)
      val _ = if Thm.prop_of proof aconv goal then () else error "different branch equation"
      val (lhs, rhs) = HOLogic.dest_eq (Readback.proposition proof)
      fun side label t = Readback.row (["isabelle", "equation", label, "-"] @
        Readback.typ (fastype_of t) @ Readback.expr t)
    in side "left" lhs ^ side "right" rhs end
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "equations"))
    (String.concat (map branch @{thms option_equations ordering_equations}))
\<close>

end
