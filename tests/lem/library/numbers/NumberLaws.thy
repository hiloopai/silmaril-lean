theory NumberLaws
  imports Lem_num_extra
begin

lemma negative_root:
  assumes "0 \<le> (k :: int)" "k ^ 2 < n" "n \<le> (k + 1) ^ 2"
  shows "integerSqrt (-n) = -k - 1"
proof -
  have lo: "real_of_int k < sqrt (real_of_int n)"
    by (rule real_less_rsqrt) (use assms in \<open>auto simp flip: of_int_power\<close>)
  have hi: "sqrt (real_of_int n) \<le> real_of_int (k + 1)"
    by (rule real_le_lsqrt) (use assms in \<open>auto simp flip: of_int_power of_int_add\<close>)
  show ?thesis
    unfolding integerSqrt_def
    by (rule floor_unique) (use lo hi in \<open>simp_all add: real_sqrt_minus\<close>)
qed

lemma different_roots: "integerSqrt (-1) \<noteq> integerSqrt (-2)"
  using negative_root[of 0 1] negative_root[of 1 2] by simp

lemma nonnegative_root:
  assumes "0 \<le> (k :: int)" "k ^ 2 \<le> n" "n < (k + 1) ^ 2"
  shows "integerSqrt n = k"
proof -
  have lo: "real_of_int k \<le> sqrt (real_of_int n)"
    by (rule real_le_rsqrt) (use assms in \<open>auto simp flip: of_int_power\<close>)
  have hi: "sqrt (real_of_int n) < real_of_int (k + 1)"
    by (rule real_less_lsqrt) (use assms in \<open>auto simp flip: of_int_power of_int_add\<close>)
  show ?thesis
    unfolding integerSqrt_def by (rule floor_unique) (use lo hi in simp_all)
qed

declare rationalPowInteger.simps [simp del]
declare realPowInteger.simps [simp del]

lemma rational_projections:
  "0 < snd (quotient_of r)"
  "coprime (fst (quotient_of r)) (snd (quotient_of r))"
  "Fract (fst (quotient_of r)) (snd (quotient_of r)) = r"
  by (rule quotient_of_denom_pos', rule quotient_of_coprime[where r = r], simp_all)

lemma rational_power:
  "rationalPowInteger b (int n) = b ^ n \<and>
   rationalPowInteger b (- int n) = (inverse b) ^ n"
  by (induction n; subst (1 2) rationalPowInteger.simps;
      simp add: power_Suc mult.commute divide_inverse Fract_of_int_quotient)

lemma real_power:
  "realPowInteger b (int n) = b ^ n \<and>
   realPowInteger b (- int n) = (inverse b) ^ n"
  by (induction n; subst (1 2) realPowInteger.simps;
      simp add: power_Suc mult.commute divide_inverse)

declare gen_pow_aux.simps [simp del]

lemma binary_step:
  fixes b :: "'a::monoid_mult"
  shows "b ^ n = (if n mod 2 = 0 then 1 else b) * (b * b) ^ (n div 2)"
proof -
  have "b ^ n = b ^ (n mod 2 + 2 * (n div 2))" by simp
  also have "... = b ^ (n mod 2) * (b * b) ^ (n div 2)"
    by (simp only: power_add power_mult power2_eq_square)
  finally show ?thesis by (cases "n mod 2 = 0") auto
qed

lemma binary_aux:
  fixes a b :: "'a::monoid_mult"
  shows "gen_pow_aux (*) a b n = a * b ^ n"
proof (induction n arbitrary: a b rule: less_induct)
  case (less n)
  show ?case
  proof (cases "n < 2")
    case True
    then have "n = 0 \<or> n = 1" by auto
    then show ?thesis by (subst gen_pow_aux.simps) auto
  next
    case False
    then have "\<exists>k. n = Suc (Suc k)" by (intro exI[of _ "n - 2"]) arith
    then obtain k where n: "n = Suc (Suc k)" by blast
    have smaller: "n div 2 < n" using False by simp
    have step: "gen_pow_aux (*) a b n =
        gen_pow_aux (*) (if n mod 2 = 0 then a else a * b) (b * b) (n div 2)"
      by (subst gen_pow_aux.simps) (simp add: n Let_def)
    show ?thesis
      by (simp only: step less.IH[OF smaller] binary_step[of b n]; simp add: mult.assoc)
  qed
qed

lemma binary_power: "gen_pow (1 :: 'a::monoid_mult) (*) b n = b ^ n"
  by (simp add: gen_pow_def binary_aux)

lemma word_power: "(b :: 'a::len word) ^ n = of_nat (unat b ^ n)"
  by simp

lemma signed_cast:
  "(scast w :: 'b::len word) = word_of_int (sint (w :: 'a::len word))"
  by (rule scast_eq)

lemma word_abs:
  "int32Abs x = word_of_int (abs (sint x))"
  "int64Abs y = word_of_int (abs (sint y))"
  by (simp_all add: int32Abs_def int64Abs_def word_sle_eq abs_if less_le_not_le)

lemma minimum_abs:
  "sint (scast (int32Abs (-2147483648)) :: 64 word) = -2147483648 \<and>
   sint (int64Abs (scast (-2147483648 :: 32 word))) = 2147483648"
  by (simp add: signed_cast word_abs)

lemma digit:
  "integerOfChar c =
   (if 48 \<le> (of_char c :: int) \<and> (of_char c :: int) \<le> 57 then of_char c - 48
    else failwith ''integerOfChar: unexpected character'')"
  by (cases c; simp add: integerOfChar_def; split if_splits; simp)

lemma helper:
  "integerOfStringHelper (rev xs) =
   foldl (\<lambda>n c. integerOfChar c + 10 * n) 0 xs"
  by (induction xs rule: rev_induct) simp_all

lemma signed_decimal:
  "integerOfString s =
   (if s \<noteq> [] \<and> hd s = CHR ''-'' then
      - foldl (\<lambda>n c. integerOfChar c + 10 * n) 0 (tl s)
    else foldl (\<lambda>n c. integerOfChar c + 10 * n) 0 s)"
  by (cases s) (auto simp add: integerOfString_def helper simp del: rev.simps split: char.splits bool.splits)

lemma malformed:
  "integerOfString ''f?A1'' \<noteq> 5001"
  by (simp add: integerOfString_def integerOfChar_def; presburger)

ML \<open>
  val laws = @{thms rational_projections rational_power real_power binary_power word_power
                     signed_cast word_abs minimum_abs
                     digit helper signed_decimal malformed
                     nonnegative_root negative_root different_roots}
  val _ = if forall (null o Thm.hyps_of) laws andalso null (Thm_Deps.all_oracles laws)
          then () else error "hypothesis or oracle in number laws"
\<close>

end
