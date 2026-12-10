module

public import Silmaril.Numeric.Ieee754.X87Extended80.Defs

public section

namespace Silmaril.Proofs.Numeric.Ieee754.X87Extended80

open Silmaril.Numeric.Ieee754 hiding classify
open Silmaril.Numeric.Ieee754.X87Extended80

@[local simp] theorem ofBits_toBits (x : X87Extended80) : ofBits x.toBits = x := by
  simp only [ofBits, toBits, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

theorem signOfBits_toBits (x : X87Extended80) : signOfBits x.toBits = x.sign := by
  unfold signOfBits sign toBits
  rw [BitVec.getLsbD_append]; rfl

theorem exponentOfBits_toBits (x : X87Extended80) : exponentOfBits x.toBits = x.exponent := by
  unfold exponentOfBits toBits exponent
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]

@[local simp] theorem sign_pack (s : Bool) (e m : Nat) : (pack s e m).sign = s := by
  unfold sign pack
  rw [BitVec.getLsbD_append]; simp

@[local simp] theorem exponent_pack (s : Bool) (e m : Nat) : (pack s e m).exponent = e % 2 ^ 15 := by
  simp only [pack, exponent, BitVec.extractLsb'_append_eq_right, BitVec.toNat_ofNat]

@[local simp] theorem significand_pack (s : Bool) (e m : Nat) :
    (pack s e m).significand.toNat = m % 2 ^ 64 := rfl

theorem integerBit_eq (x : X87Extended80) :
    x.integerBit = decide (2 ^ 63 ≤ x.significand.toNat) := by
  change x.significand.toNat.testBit 63 = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := x.significand.toNat_lt
  simp only [decide_eq_decide]
  omega

theorem ofFields_fields (x : X87Extended80) : ofFields x.fields = x := by
  change pack x.sign x.exponent x.significand.toNat = x
  have h : BitVec.ofBool x.sign = x.signExp.toBitVec.extractLsb' 15 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    simp [this, sign]
  simp only [pack, exponent, UInt64.toNat, h, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.extractLsb'_append_extractLsb']

theorem fields_eq_ofNat (x : X87Extended80) :
    x.fields = Std.Fields.ofNat (Std.X87.encoding .hardware) x.toBits.toNat := by
  have hm := congrArg (fun y => y.significand.toNat) (ofBits_toBits x).symm
  rw [fields, ← signOfBits_toBits, ← exponentOfBits_toBits, hm]
  unfold exponentOfBits ofBits UInt64.toNat
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem fields_toNat (x : X87Extended80) :
    x.fields.toNat (Std.X87.encoding .hardware) = x.toBits.toNat := by
  conv_rhs => rw [← ofFields_fields x]
  change (if x.sign then 2 ^ 79 else 0) + x.exponent * 2 ^ 64 + x.significand.toNat =
    (BitVec.ofBool x.sign ++ BitVec.ofNat 15 x.exponent ++
      BitVec.ofNat 64 x.significand.toNat).toNat
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.exponent < 2 ^ 15 from BitVec.isLt _),
    Nat.mod_eq_of_lt x.significand.toNat_lt]
  cases x.sign <;> simp [Nat.add_mul]

theorem classify_exp_zero (x : X87Extended80) (h : x.exponent = 0) :
    x.classify = if x.significand.toNat = 0 then .zero
      else if x.integerBit then .pseudoDenormal else .denormal := by
  simp only [classify, Std.X87.classify, fields, h, ↓reduceIte]
  rfl

theorem classify_exp_mid (x : X87Extended80) (h₀ : x.exponent ≠ 0)
    (hm : x.exponent ≠ 0x7FFF) :
    x.classify = if x.integerBit then .normal else .unnormal := by
  simp only [classify, Std.X87.classify, fields, Std.X87.expMax, h₀, hm, ↓reduceIte]
  rfl

theorem classify_exp_max (x : X87Extended80) (h : x.exponent = 0x7FFF) :
    x.classify =
      if !x.integerBit then
        (if x.significand.toNat = 0 then .pseudoInfinity else .pseudoNaN)
      else if x.significand.toNat = 2 ^ 63 then .infinity
      else if x.significand.toNat.testBit 62 then .quietNaN else .signalingNaN := by
  have hj : x.significand.toNat.testBit 63 = x.integerBit := rfl
  simp only [classify, Std.X87.classify, fields, Std.X87.expMax, h, Nat.reduceEqDiff,
    ↓reduceIte, hj, integerBit_eq]
  have := x.significand.toNat_lt
  by_cases hj : 2 ^ 63 ≤ x.significand.toNat
  · have : x.significand.toNat % 2 ^ 63 = 0 ↔ x.significand.toNat = 2 ^ 63 := by omega
    simp only [hj, this, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · have : x.significand.toNat % 2 ^ 63 = x.significand.toNat := by omega
    simp only [hj, this, decide_false, Bool.not_false, ↓reduceIte]

theorem datum_finite (x : X87Extended80)
    (h : x.classify = .zero ∨ x.classify = .denormal ∨
      x.classify = .pseudoDenormal ∨ x.classify = .normal) :
    x.datum = .fin x.sign
      ((x.significand.toNat : ℚ) * 2 ^ ((max x.exponent 1 : Nat) - (16446 : Int))) := by
  have he : ((max x.exponent 1 : Nat) : Int) - 16383 - 63 =
      ((max x.exponent 1 : Nat) : Int) - 16446 := by omega
  unfold datum Std.X87.decode
  unfold classify at h
  rcases h with h | h | h | h <;> rw [h] <;> simp only [Std.X87.finiteValue, fields, he]

theorem pseudoDenormal_normalizes (x : X87Extended80) (h : x.classify = .pseudoDenormal) :
    let y := pack x.sign 1 x.significand.toNat
    x.canonical? = some y ∧ y.classify = .normal ∧ y.datum = x.datum := by
  have hexp : x.exponent = 0 ∧ x.integerBit = true := by
    unfold classify Std.X87.classify fields at h
    change x.exponent = 0 ∧ x.significand.toNat.testBit 63 = true
    dsimp only at h
    split_ifs at h
    simp_all
  let y := pack x.sign 1 x.significand.toNat
  have he : y.exponent = 1 := by simp [y]
  have hm : y.significand.toNat = x.significand.toNat := by
    simp only [y, significand_pack, Nat.mod_eq_of_lt x.significand.toNat_lt]
  have hj : y.integerBit = true := by
    rw [integerBit_eq, hm, ← integerBit_eq, hexp.2]
  have hy : y.classify = .normal := by
    rw [classify_exp_mid y (by omega) (by omega), hj]
    rfl
  refine ⟨by simp [canonical?, h], hy, ?_⟩
  change y.datum = x.datum
  rw [datum_finite y (.inr (.inr (.inr hy))), datum_finite x (.inr (.inr (.inl h))),
    he, hm, hexp.1, show y.sign = x.sign from sign_pack _ _ _]
  rfl

theorem canonical?_spec (x y : X87Extended80) (h : x.canonical? = some y) :
    y.canonical? = some y ∧ y.datum = x.datum := by
  by_cases hp : x.classify = .pseudoDenormal
  · obtain ⟨hc, hn, hd⟩ := pseudoDenormal_normalizes x hp
    rw [hc, Option.some.injEq] at h
    subst y
    exact ⟨by simp [canonical?, hn], hd⟩
  · have hy : x = y := by
      unfold canonical? at h
      cases hc : x.classify <;> simp_all
    subst y
    exact ⟨h, rfl⟩

theorem canonical?_eq_some_self_iff (x : X87Extended80) :
    x.canonical? = some x ↔ x.integerBit = decide (x.exponent ≠ 0) := by
  unfold canonical?
  by_cases h : x.exponent = 0
  · rw [classify_exp_zero x h]
    have hp : pack x.sign 1 x.significand.toNat ≠ x := by
      intro he
      have := congrArg exponent he
      simp [h] at this
    by_cases hm : x.significand.toNat = 0
    · simp [hm, h, integerBit_eq]
    · cases x.integerBit <;> simp [h, hm, hp]
  by_cases hm : x.exponent = 0x7FFF
  · rw [classify_exp_max x hm]
    cases x.integerBit <;> split_ifs <;> simp_all
  rw [classify_exp_mid x h hm]
  cases x.integerBit <;> simp [h]

end Silmaril.Proofs.Numeric.Ieee754.X87Extended80
