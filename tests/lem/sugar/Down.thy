theory Down imports Printed
begin

lemma fold_members:
  "finite D \<Longrightarrow> Finite_Set.fold (\<lambda>y z. if P y then insert y z else z) {} D = {y \<in> D. P y}"
proof -
  interpret keep: comp_fun_commute "\<lambda>y z. if P y then insert y z else z"
    by standard (auto simp: fun_eq_iff)
  assume "finite D"
  then show ?thesis by (induction D rule: finite_induct) auto
qed

lemma pred_members:
  "finite (Domain R) \<Longrightarrow> y \<in> immediate_predecessors R x \<longleftrightarrow> (y,x) \<in> R"
  unfolding immediate_predecessors_def domain0_def Let_def by (auto simp: fold_members)

lemma pred_infinite:
  "infinite (Domain R) \<Longrightarrow> immediate_predecessors R x = {}"
  by (simp add: immediate_predecessors_def domain0_def)

lemma down_step:
  assumes "finite (Domain R)"
  shows "down_closure R x = fix0 (card (Domain R \<union> Range R)) (\<lambda>S. R\<inverse> `` S) {x}"
  unfolding down_closure_def domain0_def Printed.range_def Let_def
  using assms by (intro arg_cong2[where f="fix0 _"] ext) (auto simp: fold_members pred_members)

lemma stop:
  assumes "finite D" "\<And>Y. f Y \<subseteq> D"
  shows "card (D-X) \<le> n \<Longrightarrow> f (fix0 n f X) \<subseteq> fix0 n f X"
proof (induction n arbitrary: X)
  case 0
  with assms(1) have "D-X = {}" by simp
  with assms(2)[of X] show ?case by auto
next
  case (Suc n)
  show ?case
  proof (cases "f X \<subseteq> X")
    case True
    then show ?thesis by simp
  next
    case False
    with assms(2)[of X] have "D-(f X \<union> X) \<subset> D-X" by blast
    with assms(1) have "card (D-(f X \<union> X)) < card (D-X)" by (intro psubset_card_mono) auto
    with Suc.prems have "card (D-(f X \<union> X)) \<le> n" by arith
    from Suc.IH[OF this] False show ?thesis by simp
  qed
qed

lemma bounds:
  "X \<subseteq> W \<Longrightarrow> (\<And>Y. Y \<subseteq> W \<Longrightarrow> f Y \<subseteq> W) \<Longrightarrow>
    X \<subseteq> fix0 n f X \<and> fix0 n f X \<subseteq> W"
proof (induction n arbitrary: X)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "f X \<union> X \<subseteq> W" using Suc.prems by blast
  from Suc.IH[OF this] Suc.prems show ?case by (auto simp: Let_def)
qed

lemma down_members:
  assumes fin: "finite (Domain R \<union> Range R)"
  shows "y \<in> down_closure R x \<longleftrightarrow> (y,x) \<in> R\<^sup>*"
proof -
  let ?D = "Domain R \<union> Range R"
  let ?f = "\<lambda>S. R\<inverse> `` S"
  let ?W = "{y. (y,x) \<in> R\<^sup>*}"
  have eq: "down_closure R x = fix0 (card ?D) ?f {x}"
    by (rule down_step) (use fin in auto)
  have incl: "x \<in> down_closure R x \<and> down_closure R x \<subseteq> ?W"
    unfolding eq using bounds[of "{x}" ?W ?f "card ?D"]
    by (auto intro: converse_rtrancl_into_rtrancl)
  have closed: "?f (down_closure R x) \<subseteq> down_closure R x"
    unfolding eq by (intro stop[OF fin] card_mono[OF fin]) auto
  have incoming: "(y,x) \<in> R\<^sup>* \<Longrightarrow> y \<in> down_closure R x"
    by (induction rule: converse_rtrancl_induct) (use incl closed in blast)+
  with incl show ?thesis by blast
qed

lemma down_infinite:
  "infinite (Domain R \<union> Range R) \<Longrightarrow> down_closure R x = {x}"
  by (simp add: down_closure_def domain0_def Printed.range_def)

lemma domain_all: "Domain (UNIV :: (nat \<times> nat) set) = UNIV" by auto

lemma missed_edge:
  "let R = (UNIV :: (nat \<times> nat) set) in
   (1,0) \<in> R \<and> 1 \<notin> immediate_predecessors R 0 \<and> 1 \<notin> down_closure R 0"
  by (simp add: pred_infinite down_infinite domain_all)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms pred_members pred_infinite down_members down_infinite missed_edge})
          then () else error "unexpected oracle"
\<close>

end
