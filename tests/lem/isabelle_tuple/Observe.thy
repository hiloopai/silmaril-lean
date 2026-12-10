theory Observe
  imports Lem_tupleAuxiliary ClientAuxiliary
begin

ML \<open>
  fun param i = TVar ((nth ["'a", "'b", "'c"] i, 0), [\<^verbatim>\<open>HOL.type\<close>])
  fun all ty t = HOLogic.all_const ty $ Abs ("", ty, t)
\<close>

ML_file "matrices.ML"

thm_oracles Lem_tupleAuxiliary.fst_snd Lem_tupleAuxiliary.curry_uncurry Lem_tupleAuxiliary.uncurry_curry
thm_oracles ClientAuxiliary.yes

ML_val \<open>
  fun check (th, goal) =
    if Thm.prop_of th aconv goal andalso null (Thm.hyps_of th) andalso
       null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso
       Thm.nprems_of th = 0 andalso null (Thm_Deps.all_oracles [th])
    then (writeln (Thm.string_of_thm @{context} th); writeln (ML_Syntax.print_term goal))
    else error ("Unexpected proposition or dependencies: " ^ Thm.string_of_thm @{context} th)

  val laws = @{thms Lem_tupleAuxiliary.fst_snd Lem_tupleAuxiliary.curry_uncurry
                    Lem_tupleAuxiliary.uncurry_curry ClientAuxiliary.yes}
  val _ = List.app check (laws ~~ expected)
\<close>
end
