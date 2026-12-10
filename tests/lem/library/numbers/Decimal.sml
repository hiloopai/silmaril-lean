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

val digit = law "digit"
  ``!c. integerOfChar c =
        if 48 <= ORD c /\ ORD c <= 57 then &(ORD c - 48)
        else failwith "integerOfChar: unexpected character"``
  (simp[lem_num_extraTheory.integerOfChar_def] >> EVAL_TAC >>
   gen_tac >> rpt (IF_CASES_TAC >> gvs[]) >> decide_tac)

val helper = law "helper"
  ``!xs. integerOfStringHelper (REVERSE xs) =
        FOLDL (\n c. integerOfChar c + 10 * n) 0 xs``
  (Induct_on `xs` using listTheory.SNOC_INDUCT >>
   gvs[listTheory.REVERSE_SNOC, lem_num_extraTheory.integerOfStringHelper_def, listTheory.FOLDL_SNOC])

val _ = law "disagreement"
  ``integerOfStringHelper (REVERSE "f?A1") <> integerOfString "f?A1"``
  (simp[helper, digit, lem_num_extraTheory.integerOfString_def, magnitude, ASCIInumbersTheory.UNHEX] >>
   intLib.ARITH_TAC)

val digits = law "digits"
  ``!xs. EVERY (\c. 48 <= ORD c /\ ORD c <= 57) xs ==>
        integerOfStringHelper (REVERSE xs) = &(toNum xs)``
  (simp[helper, magnitude] >>
   Induct_on `xs` using listTheory.SNOC_INDUCT >>
   simp[listTheory.FOLDL_SNOC, listTheory.EVERY_SNOC] >>
   rpt strip_tac >> gvs[digit, ASCIInumbersTheory.UNHEX, integerTheory.INT_ADD, integerTheory.INT_MUL])
