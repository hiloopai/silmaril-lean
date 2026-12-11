theory Cases imports Missed
begin

lemma first_five:
  "test1 = Some 4"
  "test2 = None"
  "test3 = None"
  "test4 = Some 3"
  "test5 = Some (1,1,1)"
  by (simp_all add: test1_def test2_def test3_def test4_def test5_def M.return_def)

lemma sixth: "test6 f x =
  (case f x of None \<Rightarrow> None | Some a \<Rightarrow>
    (case f (a + 4) of None \<Rightarrow> None | Some b \<Rightarrow> f (a + b)))"
  by (auto simp: test6_def split: option.splits)

lemma unmatched:
  "missed () = undefined"
  by (simp add: missed_def M.return_def)

lemma skipped:
  "do M (Suc 0) <- None; in M.return True end = None"
  by simp

lemma scope:
  "do M x <- M.return (0 :: nat); in M.return input end = Some input"
  by (simp add: M.return_def)

lemmas checks = first_five sixth unmatched skipped scope
ML \<open>
  val ths = @{thms checks}
  val _ = if forall (null o Thm.hyps_of) ths andalso null (Thm_Deps.all_oracles ths)
          then () else error "unexpected hypothesis or oracle"
\<close>

end
