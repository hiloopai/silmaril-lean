module

public import Silmaril.Numeric.FixedPoint.Defs
public import Silmaril.Numeric.Exact.Thms
import Silmaril.Proofs.Numeric.FixedPoint.Conversion

/-! # Exact values, encoding and rescaling of Q-format words -/

public section

namespace Silmaril.Numeric.FixedPoint

theorem Format.step_pos (F : Format) : 0 < F.step := Ieee754.FlagSpec.two_zpow_pos _

/-- Also applies to real inputs, including irrational square roots. -/
theorem Format.grid_nearest_error (G : Format)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {mode : Ieee754.RoundingMode} (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (q : K) :
    |Ieee754.FlagSpec.roundAt mode (-(G.fracBits : ℤ)) q - q| ≤ 2 ^ (-(G.fracBits : ℤ)) / 2 :=
  Proofs.Numeric.FixedPoint.grid_nearest_error hm _ q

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

/-- Every input in the closed decoded interval fits after rounding, in every mode. -/
theorem round?_ne_none_of_bounds (G : Format) (mode : Ieee754.RoundingMode) {q : ℚ}
    (lo : G.storage.minValue * G.step ≤ q) (hi : q ≤ G.storage.maxValue * G.step) :
    round? G mode q ≠ none := by
  have hb := Proofs.Numeric.FixedPoint.roundedRaw_bounds G mode lo hi
  simp only [round?, ne_eq, ofRaw?_eq_none_iff, not_or, not_lt]
  exact hb

theorem round?_eq_none_iff (G : Format) (mode : Ieee754.RoundingMode) (q : ℚ) :
    round? G mode q = none ↔
      G.roundedRaw mode q < G.storage.minValue ∨ G.storage.maxValue < G.roundedRaw mode q :=
  ofRaw?_eq_none_iff G _

theorem round?_eq_some_iff (q : ℚ) (mode : Ieee754.RoundingMode) (y : Number G) :
    round? G mode q = some y ↔ Ieee754.FlagSpec.roundAt mode (-(G.fracBits : ℤ)) q = y.toRat :=
  Proofs.Numeric.FixedPoint.round?_eq_some_iff q mode y

theorem round?_nearest_error {q : ℚ} {y : Number G} {mode : Ieee754.RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : round? G mode q = some y) : |y.toRat - q| ≤ G.step / 2 := by
  rw [← (round?_eq_some_iff q mode y).mp h]
  exact G.grid_nearest_error hm q

theorem round?_down {q : ℚ} {y : Number G} (h : round? G .towardNegative q = some y) :
    y.toRat ≤ q ∧ q < y.toRat + G.step :=
  Proofs.Numeric.FixedPoint.round?_down h

theorem round?_up {q : ℚ} {y : Number G} (h : round? G .towardPositive q = some y) :
    y.toRat - G.step < q ∧ q ≤ y.toRat :=
  Proofs.Numeric.FixedPoint.round?_up h

theorem round?_towardZero (G : Format) (q : ℚ) :
    round? G .towardZero q = round? G (if 0 ≤ q then .towardNegative else .towardPositive) q :=
  Proofs.Numeric.FixedPoint.round?_towardZero G q

/-- Midpoints are resolved on the unbounded grid before testing either endpoint. -/
theorem round?_tie_even (G : Format) (q : ℚ) (h : Int.fract (q / G.step) = 1 / 2) :
    round? G .nearestTiesToEven q =
      ofRaw? G (if ⌊q / G.step⌋ % 2 = 0 then ⌊q / G.step⌋ else ⌊q / G.step⌋ + 1) := by
  simp [round?, Format.roundedRaw, Ieee754.FlagSpec.roundInt, h]

theorem round?_tie_away (G : Format) (q : ℚ) (h : Int.fract (q / G.step) = 1 / 2) :
    round? G .nearestTiesToAway q =
      ofRaw? G (if 0 ≤ q then ⌊q / G.step⌋ + 1 else ⌊q / G.step⌋) := by
  simp [round?, Format.roundedRaw, Ieee754.FlagSpec.roundInt, h, le_div_iff₀ G.step_pos]

/-- All rational rounding laws specialize to the exact signed decimal expansion. -/
theorem ofScientific?_eq (G : Format) (mode : Ieee754.RoundingMode) (m e : Int) :
    ofScientific? G mode m e = round? G mode ((m : ℚ) * 10 ^ e) := rfl

theorem ofScientific?_nearest_error {m e : Int} {y : Number G} {mode : Ieee754.RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : ofScientific? G mode m e = some y) : |y.toRat - (m : ℚ) * 10 ^ e| ≤ G.step / 2 :=
  round?_nearest_error hm h

theorem ofScientific_eq (G : Format) (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Option (Number G)) =
      round? G .nearestTiesToEven ((m : ℚ) * 10 ^ (if s then -(e : ℤ) else e)) := rfl

theorem ofScientific_error {m e : Nat} {s : Bool} {y : Number G}
    (h : OfScientific.ofScientific m s e = some y) :
    |y.toRat - (m : ℚ) * 10 ^ (if s then -(e : ℤ) else e)| ≤ G.step / 2 :=
  round?_nearest_error (Or.inl rfl) h

/-- Successful conversion decodes to the shared unbounded grid rounding, in every mode. -/
theorem rescale?_eq_some_iff (x : Number F) (mode : Ieee754.RoundingMode) (y : Number G) :
    x.rescale? G mode = some y ↔
      Ieee754.FlagSpec.roundAt mode (-(G.fracBits : ℤ)) x.toRat = y.toRat :=
  round?_eq_some_iff x.toRat mode y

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
  round?_nearest_error hm h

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
