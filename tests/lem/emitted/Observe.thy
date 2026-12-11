theory Observe imports ClientAuxiliary begin

lemma order_test: "addbits_i True False [] = [True, False]"
  by (simp add: addbits_i_def)

ML_file "Readback.ML"
ML_val \<open>
  val _ = Readback.proposition @{thm order_test}
  val _ = Readback.write [Readback.definition @{thm Client.addbits_i_def}, Readback.definition @{thm Client.keepbit_def},
    Readback.claim @{context} [@{thm Client.keepbit_def}] @{thm ClientAuxiliary.keep}]
\<close>
end
