module

public import Silmaril.Numeric.Ieee754.X87Extended80.Defs
import Silmaril.Proofs.Numeric.Ieee754.X87Extended80.Interpretation

/-! # Lossless x87 codecs, encoding classes and normalization -/

public section

namespace Silmaril.Numeric.Ieee754.X87Extended80

@[simp] theorem toBits_ofBits (b : BitVec 80) : (ofBits b).toBits = b :=
  BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 64)

@[simp] theorem ofBits_toBits (x : X87Extended80) : ofBits x.toBits = x :=
  Proofs.Numeric.Ieee754.X87Extended80.ofBits_toBits x

theorem toBits_bijective : Function.Bijective toBits :=
  ⟨Function.LeftInverse.injective ofBits_toBits, Function.RightInverse.surjective toBits_ofBits⟩

theorem signOfBits_toBits (x : X87Extended80) : signOfBits x.toBits = x.sign :=
  Proofs.Numeric.Ieee754.X87Extended80.signOfBits_toBits x

theorem exponentOfBits_toBits (x : X87Extended80) : exponentOfBits x.toBits = x.exponent :=
  Proofs.Numeric.Ieee754.X87Extended80.exponentOfBits_toBits x

theorem integerBit_toBits (x : X87Extended80) : x.toBits.getLsbD 63 = x.integerBit :=
  Proofs.Numeric.Ieee754.X87Extended80.integerBit_toBits x

@[simp] theorem sign_pack (s : Bool) (e m : Nat) : (pack s e m).sign = s :=
  Proofs.Numeric.Ieee754.X87Extended80.sign_pack s e m

@[simp] theorem exponent_pack (s : Bool) (e m : Nat) : (pack s e m).exponent = e % 2 ^ 15 :=
  Proofs.Numeric.Ieee754.X87Extended80.exponent_pack s e m

@[simp] theorem significand_pack (s : Bool) (e m : Nat) :
    (pack s e m).significand.toNat = m % 2 ^ 64 :=
  Proofs.Numeric.Ieee754.X87Extended80.significand_pack s e m

theorem exponent_lt (x : X87Extended80) : x.exponent < 2 ^ 15 := by
  rw [← exponentOfBits_toBits x]
  exact BitVec.isLt _

theorem integerBit_eq (x : X87Extended80) :
    x.integerBit = decide (2 ^ 63 ≤ x.significand.toNat) :=
  Proofs.Numeric.Ieee754.X87Extended80.integerBit_eq x

/-- Exact agreement with the standard register-image decoder. -/
theorem fields_eq_ofNat (x : X87Extended80) :
    x.fields = Std.Fields.ofNat (Std.X87.encoding .hardware) x.toBits.toNat :=
  Proofs.Numeric.Ieee754.X87Extended80.fields_eq_ofNat x

@[simp] theorem ofFields_fields (x : X87Extended80) : ofFields x.fields = x :=
  Proofs.Numeric.Ieee754.X87Extended80.ofFields_fields x

@[simp] theorem fields_ofFields (b : Std.Fields) (he : b.exp < 2 ^ 15) (hm : b.frac < 2 ^ 64) :
    (ofFields b).fields = b := by
  simp only [ofFields, fields, sign_pack, exponent_pack, significand_pack,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]

/-- The standard packing of the fields recovers all 80 bits. -/
theorem fields_toNat (x : X87Extended80) :
    x.fields.toNat (Std.X87.encoding .hardware) = x.toBits.toNat :=
  Proofs.Numeric.Ieee754.X87Extended80.fields_toNat x

/-- Exponent zero uses the same quantum on both sides of the integer-bit boundary. -/
theorem classify_exp_zero (x : X87Extended80) (h : x.exponent = 0) :
    x.classify = if x.significand.toNat = 0 then .zero
      else if x.integerBit then .pseudoDenormal else .denormal :=
  Proofs.Numeric.Ieee754.X87Extended80.classify_exp_zero x h

theorem classify_exp_mid (x : X87Extended80) (h₀ : x.exponent ≠ 0)
    (hm : x.exponent ≠ 0x7FFF) :
    x.classify = if x.integerBit then .normal else .unnormal :=
  Proofs.Numeric.Ieee754.X87Extended80.classify_exp_mid x h₀ hm

/-- At the special exponent, J must be set even for infinity and NaNs. -/
theorem classify_exp_max (x : X87Extended80) (h : x.exponent = 0x7FFF) :
    x.classify =
      if !x.integerBit then
        (if x.significand.toNat = 0 then .pseudoInfinity else .pseudoNaN)
      else if x.significand.toNat = 2 ^ 63 then .infinity
      else if x.significand.toNat.testBit 62 then .quietNaN else .signalingNaN :=
  Proofs.Numeric.Ieee754.X87Extended80.classify_exp_max x h

/-- Exact value of every finite class, including both zeros and pseudo-denormals. -/
theorem datum_finite (x : X87Extended80)
    (h : x.classify = .zero ∨ x.classify = .denormal ∨
      x.classify = .pseudoDenormal ∨ x.classify = .normal) :
    x.datum = .fin x.sign
      ((x.significand.toNat : ℚ) * 2 ^ ((max x.exponent 1 : Nat) - (16446 : Int))) :=
  Proofs.Numeric.Ieee754.X87Extended80.datum_finite x h

@[simp] theorem datum_zero (s : Bool) : (zero s).datum = .fin s 0 := by
  have hz : (zero s).classify = .zero := by cases s <;> decide +kernel
  rw [datum_finite _ (.inl hz)]
  simp only [zero, sign_pack, significand_pack, Nat.zero_mod, Nat.cast_zero, zero_mul]

/-- The three classes rejected by the x87 hardware reading. -/
theorem canonical?_eq_none_iff (x : X87Extended80) :
    x.canonical? = none ↔ x.classify = .unnormal ∨
      x.classify = .pseudoInfinity ∨ x.classify = .pseudoNaN := by
  unfold canonical?
  cases x.classify <;> simp

/-- The invalid-operand marker in the datum does not make an unsupported image a NaN. -/
theorem unsupported_datum (x : X87Extended80) (h : x.canonical? = none) :
    x.datum = .nan true ∧ Std.X87.isNaN .hardware x.fields = false := by
  have hc := (canonical?_eq_none_iff x).mp h
  unfold classify at hc
  rcases hc with hc | hc | hc <;> simp [datum, Std.X87.decode, Std.X87.isNaN, hc]

/-- Normalization changes only the exponent, preserving the exact value. -/
theorem pseudoDenormal_normalizes (x : X87Extended80) (h : x.classify = .pseudoDenormal) :
    let y := pack x.sign 1 x.significand.toNat
    x.canonical? = some y ∧ y.classify = .normal ∧ y.datum = x.datum :=
  Proofs.Numeric.Ieee754.X87Extended80.pseudoDenormal_normalizes x h

/-- Canonicalization is idempotent on success and preserves the hardware datum. -/
theorem canonical?_spec (x y : X87Extended80) (h : x.canonical? = some y) :
    y.canonical? = some y ∧ y.datum = x.datum :=
  Proofs.Numeric.Ieee754.X87Extended80.canonical?_spec x y h

/-- Canonical encodings have J set exactly when the exponent is nonzero. -/
theorem canonical?_eq_some_self_iff (x : X87Extended80) :
    x.canonical? = some x ↔ x.integerBit = decide (x.exponent ≠ 0) :=
  Proofs.Numeric.Ieee754.X87Extended80.canonical?_eq_some_self_iff x

end Silmaril.Numeric.Ieee754.X87Extended80
