theory Utils imports Printed
begin

lemma filter_members:
  "finite X \<Longrightarrow> y \<in> set_filter f X \<longleftrightarrow> y \<in> X \<and> f y"
proof -
  interpret keep: comp_fun_commute "\<lambda>x k. if f x then insert x k else k"
    by standard (auto simp: fun_eq_iff)
  assume "finite X"
  then show ?thesis unfolding set_filter_def by (induction X rule: finite_induct) auto
qed

lemma restrict_members:
  "finite r \<Longrightarrow> (x,y) \<in> restrict0 r s \<longleftrightarrow> (x,y) \<in> r \<and> x \<in> s \<and> y \<in> s"
  by (simp add: restrict0_def filter_members)

lemma option_members:
  assumes "finite X"
  shows "y \<in> set_option_map f X \<longleftrightarrow> (\<exists>x\<in>X. f x = Some y)"
proof -
  let ?step = "\<lambda>x k. case f x of Some z \<Rightarrow> insert z k | None \<Rightarrow> k"
  interpret project: comp_fun_commute ?step
    by standard (auto simp: fun_eq_iff split: option.splits)
  have eq: "set_option_map f X = Finite_Set.fold ?step {} X"
    unfolding set_option_map_def Let_def
    by (intro arg_cong2[where f="\<lambda>g X. Finite_Set.fold g {} X"] ext)
       (auto split: option.splits)
  from assms show ?thesis unfolding eq
    by (induction X rule: finite_induct) (auto split: option.splits)
qed

lemma infinite_image: "infinite X \<Longrightarrow> set_option_map f X = {}"
  by (simp add: set_option_map_def)

lemma infinite_filter: "infinite X \<Longrightarrow> set_filter f X = {}"
  by (simp add: set_filter_def)

lemma image_counterexample: "(0::nat) \<notin> set_option_map Some UNIV"
  by (simp add: infinite_image)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms filter_members restrict_members option_members
                                               infinite_image infinite_filter image_counterexample})
          then () else error "unexpected oracle"
\<close>

end
