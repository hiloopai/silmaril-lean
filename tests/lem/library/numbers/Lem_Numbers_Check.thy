theory Lem_Numbers_Check
  imports Complex_Main "HOL-Library.Word"
begin

lemma "(-7 :: int) div 3 = -3 \<and> (-7 :: int) mod 3 = 2"
  by simp

lemma "(5 :: int) div (-2) = -3 \<and> (5 :: int) mod (-2) = -1"
  by simp

lemma "(x :: int) div 0 = 0 \<and> x mod 0 = x"
  by simp

lemma "nat (abs (-7 :: int)) = 7"
  by simp

lemma "word_sless (-1 :: 32 word) 0"
  by simp

lemma "(-1 :: 32 word) div 2 = 2147483647"
  by simp

lemma unsigned_readings:
  "unat (x div y) = unat x div unat y \<and> unat (x mod y) = unat x mod unat y"
  by (simp add: unat_div_distrib unat_mod_distrib)

lemma wrapped_negative:
  "sint ((-4294967297 :: 32 word) div 2) = 2147483647 \<and>
   sint ((-1 :: 64 word) mod 3) = 0 \<and> (-1 :: int) mod 3 = 2"
  by simp

lemma "sint (2147483647 + 1 :: 32 word) = -2147483648"
  by simp

lemma "Fract n d = of_int n div of_int d"
  by (simp add: Fract_of_int_quotient)

lemma "Fract n 0 = 0"
  by (simp add: Fract_of_int_quotient)

lemma "(x :: rat) div y = x / y"
  by simp

lemma "(x :: real) div y = x / y"
  by simp

lemma "sqrt (-x) = - sqrt x"
  by (rule real_sqrt_minus)

lemma "floor (sqrt (real_of_int 5)) = 2"
  by (rule floor_unique) (auto intro!: real_le_rsqrt real_less_lsqrt)

end
