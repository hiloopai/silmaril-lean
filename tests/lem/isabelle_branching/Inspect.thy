theory Inspect
  imports Canopy
begin

lemma law: "Canopy.read xs = (xs = [])"
  by (cases xs) (simp_all add: Canopy.read_def crown_def tip_def)

lemma yes: "Canopy.read []" by (simp add: law)
lemma no_refuted: "\<not> Canopy.read [True]" by (simp add: law)

lemma fork_ext: "Canopy.Fork f = Canopy.Fork g \<longleftrightarrow> (\<forall>x. f x = g x)"
  by (simp add: fun_eq_iff)

thm law yes no_refuted fork_ext
thm_oracles law yes no_refuted fork_ext

ML_val \<open>
  fun check p th =
    if Logic.varify_global p aconv Thm.prop_of th andalso null (Thm.hyps_of th) andalso
        null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso
        Thm.nprems_of th = 0 andalso null (Thm_Deps.all_oracles [th])
    then () else error ("unexpected theorem " ^ Thm_Name.print (Thm.get_name_hint th))
  val _ = check @{prop "Canopy.read (xs :: bool list) = (xs = [])"} @{thm law}
  val _ = check @{prop "Canopy.read []"} @{thm yes}
  val _ = check @{prop "\<not> Canopy.read [True]"} @{thm no_refuted}
  val _ = check @{prop "Canopy.Fork (f :: 'a \<Rightarrow> 'a Canopy.tree) = Canopy.Fork g \<longleftrightarrow>
    (\<forall>x. f x = g x)"} @{thm fork_ext}
\<close>

end
