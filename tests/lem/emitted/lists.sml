val _ = proposition (prove (``client$addbits_h T F [] = [T; F]``, simp [addbits_h_def]))
val _ = definitions [addbits_h_def, keepbit_def]
val lem_assertion = assertion [keepbit_def]
