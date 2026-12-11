theory Verified imports Probe begin

termination
  by (relation "measure (\<lambda>z. case z of Inl (d,b,x) \<Rightarrow> (if b then 0 else 1) | Inr (e,d,b,x,y) \<Rightarrow> (if b then 2 else 3))") auto

lemma narrow_result: "narrow TYPE('b) d b x = probe_method d x"
  by (cases b) simp_all
lemma wide_result: "wide e d b x y = probe_method d x"
  by (cases b) (simp_all add: narrow_result)

lemma independent:
  "narrow TYPE('b) (d :: 'a Test_class) b x = narrow TYPE('c) d b x"
  by (simp only: narrow_result)

ML \<open>
  if null (Thm_Deps.all_oracles @{thms wide_result narrow_result independent})
  then () else error "unexpected oracle"
\<close>

end
