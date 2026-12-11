theory OptionWitness imports LemExtraDefs
begin

definition rep :: "'a option \<Rightarrow> 'a \<Rightarrow> bool" where
  "rep o1 = (\<lambda>x. o1 = Some x)"

lemma rep_inj: "rep x = rep y \<longleftrightarrow> x = y"
  by (cases x; cases y; auto simp: rep_def fun_eq_iff)
definition rep_domain :: "('a \<Rightarrow> bool) \<Rightarrow> bool" where
  "rep_domain p = (p = rep None \<or> (\<exists>x. p = rep (Some x)))"
lemma rep_domain_iff: "rep_domain p \<longleftrightarrow> (\<exists>x. p = rep x)"
  unfolding rep_domain_def by (metis option.exhaust)
lemma all_rep: "(\<forall>p. rep_domain p \<longrightarrow> Q p) \<longleftrightarrow> (\<forall>x. Q (rep x))"
  by (auto simp: rep_domain_iff)
lemma ex_rep: "(\<exists>p. rep_domain p \<and> Q p) \<longleftrightarrow> (\<exists>x. Q (rep x))"
  by (auto simp: rep_domain_iff)
lemma outside_domain: "\<not> rep_domain (\<lambda>x::bool. True)"
  by (simp add: rep_domain_def rep_def fun_eq_iff; metis not_not)
lemma case_rep:
  "case_option d f o1 = (if (\<exists>x. rep o1 x) then f (SOME x. rep o1 x) else d)"
  by (cases o1; simp add: rep_def)
lemma selector_some: "(SOME y. rep (Some x) y) = Option.the (Some x)"
  by (simp add: rep_def)
lemma map_rep:
  "rep (map_option f o1) = case_option (rep None) (\<lambda>x. rep (Some (f x))) o1"
  by (cases o1; simp)
lemma bind_rep:
  "rep (Option.bind o1 f) = case_option (rep None) (\<lambda>x. rep (f x)) o1"
  by (cases o1; simp)
lemma add_rep:
  "rep ((m ++ n) k) = case_option (rep (m k)) (\<lambda>x. rep (Some x)) (n k)"
  by (simp add: map_add_def split: option.split)
lemma conflict:
  "(([True \<mapsto> False] ++ [True \<mapsto> True]) True) = Some True"
  by simp
lemma unique_rep:
  "rep (The_opt p) = (\<lambda>x. p x \<and> (\<forall>y. p y \<longrightarrow> x = y))"
  by (rule ext) (simp add: rep_def)
lemma missing: "The_opt (\<lambda>x::bool. False) = None"
  by auto
lemma many: "The_opt (\<lambda>x::bool. True) = None"
  by auto
lemma singleton: "The_opt (\<lambda>y. y = x) = Some x"
  by simp
lemma outside:
  "The_opt (\<lambda>x::unit. True) = Some () \<and> The_opt (\<lambda>x::bool. True) = None"
  by auto

lemmas checks = rep_inj rep_domain_iff all_rep ex_rep outside_domain
  case_rep selector_some map_rep bind_rep add_rep conflict unique_rep missing many singleton outside
  The_opt_def The_opt_eq_some The_opt_eq_none

thm checks
thm_oracles checks

ML_val \<open>
  fun verify th = if null (Thm_Deps.all_oracles [th]) andalso null (Thm.hyps_of th) andalso
    null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
    then writeln (ML_Syntax.print_term (Thm.full_prop_of th))
    else error ("Unexpected dependency " ^ Thm.string_of_thm @{context} th);
  List.app verify @{thms checks}
\<close>

end
