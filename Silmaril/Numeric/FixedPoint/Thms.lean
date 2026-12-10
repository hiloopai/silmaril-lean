module

public import Silmaril.Numeric.FixedPoint.Defs
public import Silmaril.Numeric.Exact.Thms
import Silmaril.Proofs.Numeric.FixedPoint.Conversion

/-! # Exact values, encoding and rescaling of Q-format words -/

public section

namespace Silmaril.Numeric.FixedPoint

theorem Format.step_pos (F : Format) : 0 < F.step := Ieee754.FlagSpec.two_zpow_pos _

namespace Number

variable {F G : Format}

@[simp] theorem toRat_toDyadic (x : Number F) : x.toDyadic.toRat = x.toRat :=
  Exact.Dyadic.toRat_ofScaled _ _

@[simp] theorem toReal_toDyadic (x : Number F) : x.toDyadic.toReal = x.toReal := by
  simp [Dyadic.toReal, toReal]

theorem toRat_bounds (x : Number F) :
    F.storage.minValue * F.step ≤ x.toRat ∧ x.toRat ≤ F.storage.maxValue * F.step :=
  ⟨mul_le_mul_of_nonneg_right (Int.cast_le.mpr x.word.toInt_bounds.1) F.step_pos.le,
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr x.word.toInt_bounds.2) F.step_pos.le⟩

/-- Successive coefficients are one grid step apart, including across zero. -/
theorem spacing (x y : Number F) (h : y.raw = x.raw + 1) : y.toRat - x.toRat = F.step := by
  simp [toRat, h, add_mul]

theorem ofRaw?_eq_some_iff (r : Int) (x : Number F) :
    ofRaw? F r = some x ↔ r = x.raw :=
  Proofs.Numeric.FixedPoint.ofRaw?_eq_some_iff r x

@[simp] theorem ofRaw?_raw (x : Number F) : ofRaw? F x.raw = some x :=
  (ofRaw?_eq_some_iff _ x).mpr rfl

theorem ofRaw?_eq_none_iff (F : Format) (r : Int) :
    ofRaw? F r = none ↔ r < F.storage.minValue ∨ F.storage.maxValue < r := by
  simp [ofRaw?, Integer.ofInt?]
  omega

theorem bits_ofRawWrapping (F : Format) (r : Int) :
    (ofRawWrapping F r).word.bits.toNat = (r % (2 ^ F.storage.width : Nat)).toNat :=
  BitVec.toNat_ofInt r

theorem raw_ofRawSaturating (F : Format) (r : Int) :
    (ofRawSaturating F r).raw = max F.storage.minValue (min F.storage.maxValue r) :=
  Proofs.Numeric.FixedPoint.raw_ofRawSaturating F r

theorem ofRaw?_agrees {r : Int} {x : Number F} (h : ofRaw? F r = some x) :
    ofRawWrapping F r = x ∧ ofRawSaturating F r = x :=
  Proofs.Numeric.FixedPoint.ofRaw?_agrees h

/-- Exact encoding succeeds precisely on the finite grid and determines the word uniquely. -/
theorem ofRat?_eq_some_iff (q : ℚ) (x : Number F) :
    ofRat? F q = some x ↔ q = x.toRat :=
  Proofs.Numeric.FixedPoint.ofRat?_eq_some_iff q x

@[simp] theorem ofRat?_toRat (x : Number F) : ofRat? F x.toRat = some x :=
  (ofRat?_eq_some_iff _ x).mpr rfl

theorem toRat_injective : Function.Injective (toRat (F := F)) :=
  fun _ _ h => Option.some.inj (by simpa using congrArg (ofRat? F) h)

/-- Successful conversion decodes to the shared unbounded grid rounding, in every mode. -/
theorem rescale?_eq_some_iff (x : Number F) (mode : Ieee754.RoundingMode) (y : Number G) :
    x.rescale? G mode = some y ↔
      Ieee754.FlagSpec.roundAt mode (-(G.fracBits : ℤ)) x.toRat = y.toRat :=
  Proofs.Numeric.FixedPoint.rescale?_eq_some_iff x mode y

/-- Overflow is determined by the rounded coefficient, even at the range endpoints. -/
theorem rescale?_eq_none_iff (x : Number F) (G : Format) (mode : Ieee754.RoundingMode) :
    x.rescale? G mode = none ↔
      G.roundedRaw mode x.toRat < G.storage.minValue ∨
      G.storage.maxValue < G.roundedRaw mode x.toRat :=
  ofRaw?_eq_none_iff G _

theorem rescale?_agrees {x : Number F} {y : Number G} {mode : Ieee754.RoundingMode}
    (h : x.rescale? G mode = some y) :
    x.rescaleWrapping G mode = y ∧ x.rescaleSaturating G mode = y :=
  ofRaw?_agrees h

/-- Either nearest direction errs by at most half a destination step on success. -/
theorem rescale?_nearest_error {x : Number F} {y : Number G} {mode : Ieee754.RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : x.rescale? G mode = some y) : |y.toRat - x.toRat| ≤ G.step / 2 :=
  Proofs.Numeric.FixedPoint.rescale?_nearest_error hm h

/-- A finer or equal grid eliminates rounding error, but can still overflow. -/
theorem rescale?_of_le (x : Number F) (G : Format) (mode : Ieee754.RoundingMode)
    (h : F.fracBits ≤ G.fracBits) :
    x.rescale? G mode = ofRat? G x.toRat :=
  Proofs.Numeric.FixedPoint.rescale?_of_le x G mode h

@[simp] theorem rescale?_self (x : Number F) (mode : Ieee754.RoundingMode) :
    x.rescale? F mode = some x := by
  rw [rescale?_of_le x F mode le_rfl, ofRat?_toRat]

end Number
end Silmaril.Numeric.FixedPoint
