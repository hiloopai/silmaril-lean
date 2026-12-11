module

public import Silmaril.Numeric.FixedPoint.Defs
import Silmaril.Numeric.Integer.Conversion
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.FixedPoint

open Silmaril.Numeric Silmaril.Numeric.FixedPoint
open Ieee754.FlagSpec
open Number

variable {F G : Format}

theorem ofRaw?_eq_some_iff (r : Int) (x : Number F) :
    ofRaw? F r = some x ↔ r = x.raw := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Integer.ofInt?_value hw).symm
  · rintro rfl
    simp [ofRaw?, raw]

theorem raw_ofRawSaturating (F : Format) (r : Int) :
    (ofRawSaturating F r).raw = max F.storage.minValue (min F.storage.maxValue r) := by
  apply Integer.ofInt?_value
  have h := (Integer.ofIntWrapping F.storage 0).toInt_bounds
  have bounds : F.storage.minValue ≤ F.storage.maxValue := h.1.trans h.2
  simp [Integer.ofInt?, ofRawSaturating, Integer.ofIntSaturating, Integer.ofIntWrapping, bounds]

theorem ofRaw?_agrees {r : Int} {x : Number F} (h : ofRaw? F r = some x) :
    ofRawWrapping F r = x ∧ ofRawSaturating F r = x := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, congrArg Number.mk (Integer.ofIntSaturating_agrees hw)⟩
  have bounds := Integer.ofInt?_bounds hw
  simp only [Integer.ofInt?, ite_eq_left bounds, Option.some.injEq] at hw
  exact congrArg Number.mk hw

theorem ofRat?_eq_some_iff (q : ℚ) (x : Number F) :
    ofRat? F q = some x ↔ q = x.toRat := by
  constructor
  · unfold ofRat?
    dsimp only
    split
    · rename_i h
      intro hx
      rw [(ofRaw?_eq_some_iff _ x).mp hx] at h
      exact h.symm
    · simp
  · rintro rfl
    have hs : F.step ≠ 0 := two_zpow_ne_zero _
    simp [ofRat?, toRat, hs, ofRaw?_eq_some_iff]

theorem round?_eq_some_iff (q : ℚ) (mode : Ieee754.RoundingMode) (y : Number G) :
    round? G mode q = some y ↔ roundAt mode (-(G.fracBits : ℤ)) q = y.toRat := by
  rw [round?, ofRaw?_eq_some_iff]
  change _ ↔ (G.roundedRaw mode q : ℚ) * G.step = (y.raw : ℚ) * G.step
  have hs : G.step ≠ 0 := two_zpow_ne_zero _
  simp [hs]

theorem rescale?_of_le (x : Number F) (G : Format) (mode : Ieee754.RoundingMode)
    (h : F.fracBits ≤ G.fracBits) :
    x.rescale? G mode = ofRat? G x.toRat := by
  have he : -(G.fracBits : ℤ) ≤ -(F.fracBits : ℤ) := by omega
  have hf := (roundAt_eq_self_iff mode (-(G.fracBits : ℤ)) x.toRat).mpr
    (intMul_of_le (K := ℚ) he x.raw)
  apply Option.ext
  intro y
  rw [rescale?, round?_eq_some_iff, hf, ofRat?_eq_some_iff]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem nearest_error {mode : Ieee754.RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway) (q : K) :
    |(roundInt mode q : K) - q| ≤ 1 / 2 := by
  have h := Int.floor_add_fract q
  rw [abs_le]
  rcases lt_trichotomy (Int.fract q) (1 / 2) with hl | he | hu
  · rw [roundInt_nearest_of_fract_lt hm hl]
    constructor <;> linarith [Int.fract_nonneg q]
  · have lo : (⌊q⌋ : K) ≤ (roundInt mode q : K) :=
      Int.cast_le.mpr (floor_le_roundInt mode q)
    have hi : (roundInt mode q : K) ≤ (⌊q⌋ : K) + 1 := by
      exact_mod_cast roundInt_le_floor_add_one mode q
    constructor <;> linarith
  · rw [roundInt_nearest_of_lt_fract hm hu, Int.cast_add, Int.cast_one]
    constructor <;> linarith [Int.fract_lt_one q]

theorem grid_nearest_error {mode : Ieee754.RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway) (e : ℤ) (q : K) :
    |roundAt mode e q - q| ≤ 2 ^ e / 2 := by
  have hs : (0 : K) < 2 ^ e := two_zpow_pos e
  have he := mul_le_mul_of_nonneg_right (nearest_error hm (q / 2 ^ e)) hs.le
  have scale (v : K) : |v| * 2 ^ e = |v * 2 ^ e| := by rw [abs_mul, abs_of_pos hs]
  rw [scale, sub_mul, div_mul_cancel₀ _ hs.ne'] at he
  simpa [roundAt, div_eq_mul_inv, mul_comm] using he

theorem roundedRaw_bounds (G : Format) (mode : Ieee754.RoundingMode) {q : ℚ}
    (lo : G.storage.minValue * G.step ≤ q) (hi : q ≤ G.storage.maxValue * G.step) :
    G.storage.minValue ≤ G.roundedRaw mode q ∧ G.roundedRaw mode q ≤ G.storage.maxValue := by
  have hs : 0 < G.step := two_zpow_pos _
  have hl := roundInt_mono mode ((le_div_iff₀ hs).mpr lo)
  have hu := roundInt_mono mode ((div_le_iff₀ hs).mpr hi)
  simpa [Format.roundedRaw] using And.intro hl hu

theorem round?_down {q : ℚ} {y : Number G} (h : round? G .towardNegative q = some y) :
    y.toRat ≤ q ∧ q < y.toRat + G.step := by
  have hs : 0 < G.step := two_zpow_pos _
  have hr : ⌊q / G.step⌋ = y.raw := (ofRaw?_eq_some_iff _ y).mp h
  obtain ⟨hl, hu⟩ := Int.floor_eq_iff.mp hr
  exact ⟨(le_div_iff₀ hs).mp hl, by simpa [toRat, add_mul] using (div_lt_iff₀ hs).mp hu⟩

theorem round?_up {q : ℚ} {y : Number G} (h : round? G .towardPositive q = some y) :
    y.toRat - G.step < q ∧ q ≤ y.toRat := by
  have hs : 0 < G.step := two_zpow_pos _
  have hr : ⌈q / G.step⌉ = y.raw := (ofRaw?_eq_some_iff _ y).mp h
  obtain ⟨hl, hu⟩ := Int.ceil_eq_iff.mp hr
  exact ⟨by simpa [toRat, sub_mul] using (lt_div_iff₀ hs).mp hl, (div_le_iff₀ hs).mp hu⟩

theorem round?_towardZero (G : Format) (q : ℚ) :
    round? G .towardZero q = round? G (if 0 ≤ q then .towardNegative else .towardPositive) q := by
  have hs : 0 < G.step := two_zpow_pos _
  have he : 0 ≤ q / G.step ↔ 0 ≤ q := by rw [le_div_iff₀ hs, zero_mul]
  by_cases h : 0 ≤ q <;> simp [round?, Format.roundedRaw, roundInt, he, h]

end Silmaril.Proofs.Numeric.FixedPoint
