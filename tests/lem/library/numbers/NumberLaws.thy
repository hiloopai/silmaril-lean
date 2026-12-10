theory NumberLaws
  imports Lem_num
begin

declare rationalPowInteger.simps [simp del]
declare realPowInteger.simps [simp del]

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

ML \<open>
  val laws = @{thms rational_power real_power binary_power word_power}
  val _ = if forall (null o Thm.hyps_of) laws andalso null (Thm_Deps.all_oracles laws)
          then () else error "hypothesis or oracle in power laws"
\<close>

end
