theory Cube_Beta
imports "Cube.Cube"
begin

lemma raw_expansion: "(\<^bold>\<lambda>x:\<box>. *) \<cdot> \<box> : \<box>"
  unfolding beta by (rule s_b)

lemma (in L2) polymorphic_identity:
  "(\<^bold>\<lambda>A:*. \<^bold>\<lambda>x:A. x) : (\<Prod>A:*. A \<rightarrow> A)"
  by (rule lam_bs, rule s_b, rule lam_ss, assumption+, rule pi_ss, assumption+)

end
