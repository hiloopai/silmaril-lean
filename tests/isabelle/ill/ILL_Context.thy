theory ILL_Context
  imports "Sequents.ILL"
begin

lemma extra_input: "!0, $F :=: $F"
  by (rule context4b, rule context1)

lemma consume_zero: "!0 \<turnstile> 0"
  by (rule derelict, rule identity)

lemma arbitrary_sequent: "$F \<turnstile> B"
  apply (rule ILL.cut[of "<<>>" "<<!0>>" "<<>>" "<<>>" F "<<>>" "<<>>" "<<>>" F 0 B])
    apply (rule extra_input)
   apply (rule consume_zero)
  apply (rule zerol)
  done

lemma empty_zero: "\<turnstile> 0"
  by (rule arbitrary_sequent)

thm arbitrary_sequent empty_zero
thm_oracles arbitrary_sequent empty_zero

end
