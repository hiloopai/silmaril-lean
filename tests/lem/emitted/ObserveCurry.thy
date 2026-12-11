theory ObserveCurry imports ClientAuxiliary begin

ML_file "Readback.ML"
ML_val \<open>
  (* Close the instantiated definition by abstracting precisely the
     argument of the LHS. The kernel proves the resulting equation. *)
  fun close th =
    let val d = Thm.strip_shyps th
        val (lhs, rhs) = HOLogic.dest_eq (Readback.proposition d)
        val (head, f) = dest_comb lhs
        val eqn = HOLogic.mk_Trueprop (HOLogic.mk_eq (head, Term.lambda f rhs))
    in Goal.prove @{context} [] [] eqn
      (fn {context, ...} => simp_tac (fold Simplifier.add_simp [@{thm fun_eq_iff}, d] context) 1)
    end
  val _ = Readback.write [
    Readback.definition (close @{thm Lem_function.curry_def[where 'a=bool and 'b=bool and 'c=bool]}),
    Readback.definition (close @{thm Lem_function.curry_def[where 'a=bool and 'b="bool list" and 'c=nat]}),
    Readback.definition @{thm Client.matches_def},
    Readback.claim @{context} @{thms Client.matches_def Lem_function.curry_def} @{thm ClientAuxiliary.different}]
\<close>
end
