(* General theorems about the actual generated definitions. *)
fun law name goal tac = save_thm (name, checked name (prove (goal, tac)))

val succ_rules = intLib.ARITH_PROVE
  ``(&(SUC n) : int) > 0 /\ ~(-(&(SUC n):int) > 0) /\
    (&(SUC n) : int) - 1 = &n /\ -(&(SUC n):int) + 1 = -&n``

val _ = law "rational_power"
  ``!n b. rationalPowInteger b (&n) = rat_expn b n /\
          rationalPowInteger b (-&n) = rat_expn (rat_minv b) n``
  (Induct >> gen_tac >> conj_tac >>
  simp[Once rational_eq, ratTheory.rat_expn_def, ratTheory.RAT_DIV_MULMINV,
       ratTheory.RAT_MUL_COMM, succ_rules])

val _ = law "real_power"
  ``!n b. realPowInteger b (&n) = b pow n /\
          realPowInteger b (-&n) = (inv b) pow n``
  (Induct >> gen_tac >> conj_tac >>
  simp[Once real_eq, realTheory.pow, realTheory.real_div,
       realTheory.REAL_MUL_COMM, succ_rules])

val _ = law "signed_word"
  ``!w : 'a word. lem$w2int w = integer_word$w2i w``
  (rw[lemTheory.w2int_def, integer_wordTheory.w2i_eq_w2n, wordsTheory.INT_MAX_def,
     wordsTheory.UINT_MAX_def] >>
  mp_tac wordsTheory.ZERO_LT_INT_MIN >> mp_tac wordsTheory.ZERO_LT_dimword >>
  intLib.ARITH_TAC)

val _ = law "integer_word"
  ``!i. int32FromInteger i = i2w i /\ int64FromInteger i = i2w i``
  (rw[lem_numTheory.int32FromInteger_def, lem_numTheory.int64FromInteger_def,
     integer_wordTheory.i2w_def, integerTheory.INT_ABS] >> gvs[])

(* Keep the exponent unbounded when interpreting modular multiplication. *)
val split_exp = prove (
  ``!b n:num. b ** n = (if n MOD 2 = 0 then 1 else b) * (b ** 2) ** (n DIV 2)``,
  rpt gen_tac >> `n MOD 2 = 0 \/ n MOD 2 = 1` by (Cases_on `EVEN n` >> simp[arithmeticTheory.MOD_2]) >>
  `b ** n = b ** (n MOD 2 + 2 * (n DIV 2))` by
    (AP_TERM_TAC >> mp_tac (Q.SPEC `n` (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0n < 2``))) >>
     decide_tac) >>
  pop_assum SUBST1_TAC >>
  simp[arithmeticTheory.EXP_ADD, arithmeticTheory.EXP_EXP_MULT])

val binary_aux = prove (
  ``!n a b. gen_pow_aux (\x y. word_mul x y) (n2w a:'a word) (n2w b) n = n2w (a * b ** n)``,
  completeInduct_on `n` >> rpt gen_tac >>
  Cases_on `n` >- simp[Once gen_pow_aux_def] >>
  Cases_on `n'` >- simp[Once gen_pow_aux_def, wordsTheory.word_mul_n2w] >>
  simp[Once gen_pow_aux_def] >>
  IF_CASES_TAC >> gvs[wordsTheory.word_mul_n2w] >>
  SUBST1_TAC (Q.SPECL [`b`,`SUC (SUC n)`] split_exp) >>
  gvs[arithmeticTheory.MULT_ASSOC])

val _ = law "word_power"
  ``(!b n. int32Pow b n = n2w (w2n b ** n)) /\
     (!b n. int64Pow b n = n2w (w2n b ** n))``
  (conj_tac >> rpt gen_tac >> Cases_on `b` >>
  simp[lem_numTheory.int32Pow_def, lem_numTheory.int64Pow_def, gen_pow_def,
       binary_aux] >> rw[])
