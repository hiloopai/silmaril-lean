theory LK_Examples
  imports "Sequents.LK"
begin

lemma all_ex: "(\<forall>x. P(x)) \<turnstile> (\<exists>x. P(x))"
  by (rule allL, rule exR, rule basic)

lemma equality_symmetry: "\<turnstile> a = b \<longrightarrow> b = a"
  by (rule impR, rule subst, rule refl)

lemma unique_description: "(THE x. x = a) \<equiv> a"
  by (rule eq_reflection, rule The [where a=a], rule refl, rule basic)

lemma discharge: "(\<turnstile> P \<Longrightarrow> \<turnstile> False) \<Longrightarrow> P \<turnstile> False"
  by (rule monotonic)

thm all_ex equality_symmetry unique_description discharge
thm_oracles all_ex equality_symmetry unique_description discharge

end
