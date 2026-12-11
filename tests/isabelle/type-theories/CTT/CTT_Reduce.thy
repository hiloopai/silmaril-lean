theory CTT_Reduce
imports "CTT.CTT"
begin

lemma dependent_pair:
  "x : N \<Longrightarrow> <x,eq> : (\<Sum>y:N. Eq(N,x,y))"
  by (rule SumI, assumption, rule EqI, rule refl_elem, assumption)

lemma diagonal:
  "(\<^bold>\<lambda>x. <x,eq>) : (\<Prod>x:N. \<Sum>y:N. Eq(N,x,y))"
  by (rule ProdI, rule NF, rule dependent_pair, assumption)

text \<open>The same unannotated lambdas occur at two different domains.\<close>

lemma off_domain:
  "(\<^bold>\<lambda>x. 0) = (\<^bold>\<lambda>x. succ(0)) : F \<longrightarrow> N"
proof (rule ProdIL)
  show "F type" by (rule FF)
next
  fix x
  assume hx: "x : F"
  have "Eq(N, 0, succ(0)) type" by (rule EqF, rule NF, rule NI0, rule NI_succ, rule NI0)
  then have "contr(x) : Eq(N, 0, succ(0))" by (rule FE[OF hx])
  then show "0 = succ(0) : N" by (rule EqE)
qed

lemma on_domain:
  "(\<^bold>\<lambda>x. 0) = (\<^bold>\<lambda>x. succ(0)) : N \<longrightarrow> N"
proof -
  have t: "(\<^bold>\<lambda>x. 0) : N \<longrightarrow> N" by (rule ProdI, rule NF, rule NI0)
  show "PROP ?thesis" by (rule trans_red[OF refl_elem[OF t] red_if_equal[OF off_domain]])
qed

lemma empty_inhabited: "0 : F"
proof -
  have a: "(\<^bold>\<lambda>x. 0) ` 0 = 0 : N" by (rule ProdC, rule NI0, rule NI0)
  have b: "(\<^bold>\<lambda>x. succ(0)) ` 0 = succ(0) : N"
    by (rule ProdC, rule NI0, rule NI_succ, rule NI0)
  have c: "(\<^bold>\<lambda>x. 0) ` 0 = (\<^bold>\<lambda>x. succ(0)) ` 0 : N"
    by (rule ProdEL[OF on_domain refl_elem[OF NI0]])
  have e: "0 = succ(0) : N" by (rule trans_elem[OF sym_elem[OF a] trans_elem[OF c b]])
  show "PROP ?thesis" by (rule zero_ne_succ[OF NI0 e])
qed

end
