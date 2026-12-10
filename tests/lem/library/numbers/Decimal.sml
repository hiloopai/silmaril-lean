(* Equations of the generated signed parser and its primitive digit function. *)
val magnitude = law "magnitude"
  ``!xs. toNum xs = FOLDL (\n c. UNHEX c MOD 10 + 10 * n) 0 xs``
  (Induct_on `xs` using listTheory.SNOC_INDUCT >>
   gvs[listTheory.REVERSE_SNOC, ASCIInumbersTheory.num_from_dec_string_def, ASCIInumbersTheory.s2n_def,
        numposrepTheory.l2n_def, listTheory.FOLDL_SNOC])

val _ = law "signed_decimal"
  ``!s. integerOfString s =
       if s <> [] /\ HD s = #"-" then - &(toNum (TL s)) else &(toNum s)``
  (Cases >> simp[lem_num_extraTheory.integerOfString_def])

val _ = law "malformed"
  ``integerOfString "f?A1" = 5001``
  (simp[lem_num_extraTheory.integerOfString_def, magnitude, ASCIInumbersTheory.UNHEX] >> EVAL_TAC)

val _ = law "unhex"
  ``!c. UNHEX c =
    let b = ORD c in
      if 48 <= b /\ b <= 57 then b - 48 else
      if 97 <= b /\ b <= 102 then 10 + b - 97 else
      if 65 <= b /\ b <= 70 then 10 + b - 65 else 0``
  (simp[ASCIInumbersTheory.UNHEX] >> EVAL_TAC)
