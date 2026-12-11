(* Results for the ordinary integerSqrt definition. *)
val _ = law "nonnegative_root"
  ``!k n:num. k ** 2 <= n /\ n < (k+1) ** 2 ==> integerSqrt (&n) = &k``
  (rpt strip_tac >> simp[integerSqrt_def, intrealTheory.INT_FLOOR] >>
   mp_tac (Q.SPECL [`&k pow 2`,`&n`] realTheory.SQRT_MONO_LE) >>
   mp_tac (Q.SPECL [`&n`,`&(k+1) pow 2`] realTheory.SQRT_MONO_LT) >>
   simp[realTheory.POW_2_SQRT] >>
   simp[realTheory.POW_2, realTheory.REAL_MUL, realTheory.REAL_ADD])

val _ = law "negative_root"
  ``!i:int. i < 0 ==> integerSqrt i = (flr (@x:real. F) : int)``
  (rpt strip_tac >>
   `real_of_int i < real_of_int 0` by asm_simp_tac bool_ss [intrealTheory.real_of_int_lt] >>
   pop_assum (ASSUME_TAC o REWRITE_RULE [intrealTheory.real_of_int_num]) >>
   `!(u:real). u pow 2 <> real_of_int i` by
     (gen_tac >> mp_tac (SPEC ``u:real`` realTheory.REAL_LE_POW2) >>
      realLib.REAL_ASM_ARITH_TAC) >>
   simp[integerSqrt_def, realTheory.sqrt_def])
