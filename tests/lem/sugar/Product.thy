theory Product imports Printed
begin

lemma implicit: "test48 = UNIV"
  by (simp add: test48_def)

lemma empty: "test53 = {}"
  by (simp add: test53_def)

lemma witness: "test58 TYPE('a)"
  by (auto simp: test58_def intro: exI[of _ True])

lemma row:
  "List.foldr (\<lambda>y z. insert (x,y) z) ys z = ({x} \<times> set ys) \<union> z"
  by (induction ys) auto

lemma finite_result:
  assumes "finite X"
  shows "test51 X ys = X \<times> set ys"
proof -
  let ?f = "\<lambda>x z. ({x} \<times> set ys) \<union> z"
  interpret rows: comp_fun_commute ?f
    by standard (auto simp: fun_eq_iff)
  have "Finite_Set.fold ?f {} X = X \<times> set ys"
    using assms by (induction X rule: finite_induct) auto
  then show ?thesis by (simp add: test51_def row)
qed

lemma infinite_result: "infinite X \<Longrightarrow> test51 X ys = {}"
  by (simp add: test51_def)

lemma agrees_iff: "test51 X ys = X \<times> set ys \<longleftrightarrow> finite X \<or> ys = []"
  by (cases "finite X") (auto simp: finite_result infinite_result eq_commute[of "{}"])

lemma infinite_counterexample: "(0::nat, True) \<notin> test51 UNIV [True]"
  by (simp add: infinite_result)

lemma both_iff: "test54 p xs \<longleftrightarrow> (\<forall>y \<in> set xs. \<forall>z \<in> set xs. p y (fst z) (snd z))"
  by (simp add: test54_def split_beta)

lemma first_iff: "test55 p xs \<longleftrightarrow> (\<forall>y \<in> set xs. \<forall>z \<in> set xs. p y (fst z))"
  by (simp add: test55_def split_beta)

lemma seconds: "test62 z xs = map snd xs"
  unfolding test62_def by (induction xs) (auto split: prod.splits)

lemma projection: "test66 = {2}"
  by (auto simp: test66_def)

lemmas checks = implicit empty witness both_iff first_iff seconds projection
  finite_result infinite_result agrees_iff infinite_counterexample
ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms checks})
          then () else error "unexpected oracle"
\<close>

end
