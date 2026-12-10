Theory NumbersCheck
Ancestors
  integer words integer_word ASCIInumbers rat intreal
Libs
  wordsLib intLib intReduce

Theorem signed_floor:
   ((~7 : int) / 3 = ~3) /\ ((~7 : int) % 3 = 2) /\
   ((5 : int) / ~2 = ~3) /\ ((5 : int) % ~2 = ~1)
Proof
  EVAL_TAC
QED

Theorem decimal:
  toNum "f?A1" = 5001
Proof
  simp[ASCIInumbersTheory.num_from_dec_string_def,
       ASCIInumbersTheory.s2n_def, ASCIInumbersTheory.UNHEX] >> EVAL_TAC
QED

Theorem word:
  ((-1w : word32) < 0w) /\ (word_div (-1w : word32) 2w = 2147483647w)
Proof
  EVAL_TAC
QED

Theorem unsigned_zero:
  (word_div (19w : word64) 0w = 0w) /\ (word_mod (19w : word64) 0w = 19w)
Proof
  EVAL_TAC >> simp[arithmeticTheory.DIV_0, arithmeticTheory.MOD_0]
QED

Theorem unsigned_readings:
  !x y : 'a word.
    w2n (word_div x y) = w2n x DIV w2n y /\
    w2n (word_mod x y) = w2n x MOD w2n y
Proof
  rpt gen_tac >>
  Cases_on ‘w2n y = 0’
  >- simp[wordsTheory.word_div_def, wordsTheory.word_mod_def,
          arithmeticTheory.DIV_0, arithmeticTheory.MOD_0] >>
  ‘0 < w2n y’ by simp[] >>
  simp[wordsTheory.word_div_def, wordsTheory.word_mod_def] >>
  metis_tac[wordsTheory.w2n_lt, arithmeticTheory.DIV_LESS_EQ,
            arithmeticTheory.MOD_LESS_EQ, arithmeticTheory.LESS_EQ_LESS_TRANS,
            arithmeticTheory.LESS_MOD]
QED

Theorem wrapped_negative:
  w2i (word_div (-4294967297w : word32) 2w) = 2147483647 /\
  w2i (word_mod (-1w : word64) 3w) = 0 /\ (~1 : int) % 3 = 2
Proof
  EVAL_TAC
QED

Theorem positive_denominator:
  !r. 0 < RATD r
Proof
  simp[]
QED

Theorem fraction_printer_zero:
  !n. rat_cons n 0 = rat_minv 0
Proof
  ‘frac_nmr (rep_rat 0) = 0’ by
    metis_tac[ratTheory.RAT_EQ0_NMR, ratTheory.rat_nmr_def] >>
  simp[ratTheory.rat_cons_def, ratTheory.rat_minv_def, fracTheory.frac_minv_def,
       fracTheory.frac_sgn_def, intExtensionTheory.SGN_def]
QED

Theorem fraction_body_zero:
  !n. rat_of_int n / rat_of_int 0 = rat_of_int n * rat_minv 0
Proof
  simp[ratTheory.RAT_DIV_MULMINV]
QED

Theorem fraction_agrees:
  !n d. d <> 0 ==> rat_of_int n / rat_of_int d = rat_cons n d
Proof
  rpt strip_tac >>
  simp[ratTheory.RAT_OF_INT_CALCULATE, ratTheory.RAT_DIV_CALCULATE,
       fracTheory.NMR, fracTheory.FRAC_DIV_CALCULATE, ratTheory.rat_cons_def] >>
  ‘SGN n * SGN d * ABS n = (ABS n * SGN n) * SGN d’ by
    metis_tac[integerTheory.INT_MUL_COMM, integerTheory.INT_MUL_ASSOC] >>
  simp[intExtensionTheory.MUL_ABS_SGN]
QED

Theorem fraction_agrees_iff:
  !n d. (rat_of_int n / rat_of_int d = rat_cons n d) <=>
        d <> 0 \/ rat_minv 0 = 0 \/ n = 1
Proof
  rpt gen_tac >> Cases_on ‘d = 0’
  >- (asm_rewrite_tac[fraction_printer_zero, fraction_body_zero] >>
      Cases_on ‘rat_minv 0 = 0’ >- simp[] >>
      ‘rat_of_int 1 * rat_minv 0 = rat_minv 0’ by simp[] >>
      metis_tac[ratTheory.RAT_EQ_RMUL, ratTheory.rat_of_int_11]) >>
  simp[fraction_agrees]
QED
