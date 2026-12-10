module

public import Silmaril.Numeric.Approx.Integer.Posit.Defs
public import Silmaril.Numeric.Approx.Integer.Thms
import Silmaril.Numeric.Unum.TypeIII.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric.Approx Silmaril.Numeric.Unum.TypeIII

variable {n : ℕ}

theorem posit_checked (h : 2 ≤ n) (z : ℤ) :
    checkedPositInt h z ≠ none ↔ ExactInt (Posit n) z := by
  simpa [checkedPositInt, ExactInt, Option.isSome_iff_ne_none] using
    (Posit.representable_iff h (z : ℚ)).symm

private theorem value_int (p : Posit n) (z : ℤ) :
    toValue p = Value.finite z ↔ p.toRat? = some (z : ℚ) := by
  simpa using (p.toRat?_eq_some (z : ℚ)).symm

theorem posit_checked_roundTrips (h : 2 ≤ n) {z : ℤ} (hz : checkedPositInt h z ≠ none) :
    RoundTrips (checkedPositInt h) z := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hz
  have hv := (Posit.ofRat?_eq_some_iff h z p).mp hp
  simp only [RoundTrips, observeInt, hp, Option.map_some, (value_int p z).mpr hv]

theorem posit_roundTrips (h : 2 ≤ n) (z : ℤ) :
    RoundTrips (positInt h) z ↔ ExactInt (Posit n) z := by
  refine ⟨RoundTrips.exactInt, ?_⟩
  rintro ⟨p, hp⟩
  have he := Posit.roundRat_toRat? h ((value_int p z).mp hp)
  simp only [RoundTrips, observeInt, positInt, he, Option.map_some, hp]

theorem posit_exactInt_neg (z : ℤ) : ExactInt (Posit n) (-z) ↔ ExactInt (Posit n) z := by
  have aux (a : ℤ) (ha : ExactInt (Posit n) a) : ExactInt (Posit n) (-a) := by
    obtain ⟨p, hp⟩ := ha
    refine ⟨-p, (value_int _ _).mpr ?_⟩
    simp [(value_int p a).mp hp]
  exact ⟨fun h => by simpa using aux (-z) h, aux z⟩

theorem posit_exactInt_bound {z : ℤ} (hz : ExactInt (Posit n) z) :
    |(z : ℚ)| ≤ (2 : ℚ) ^ (4 * ((n : ℤ) - 2)) := by
  obtain ⟨p, hp⟩ := hz
  have he := (value_int p z).mp hp
  cases hx : p.decode with
  | none => simp [Posit.toRat?, hx] at he
  | some x =>
    simp only [Posit.toRat?, hx, Option.map_some, Option.some.injEq] at he
    rw [← he]
    by_cases h : x = 0
    · simp [h]; exact zpow_nonneg (by decide) _
    · exact (p.magnitude_bounds x hx h).2

theorem posit8_exactIntRange : ExactIntRange (Posit 8) 16 16 := by
  have small : ∀ i : Fin 17, checkedPositInt (n := 8) (by decide) i.val ≠ none := by
    decide +kernel
  have run : IntRun (fun k => ExactInt (Posit 8) k) 16 := by
    apply (intRun_finite 16).mpr
    constructor
    · intro k hk
      exact (posit_checked (by decide) _).mp (small ⟨k, by omega⟩)
    · rw [← posit_checked (n := 8) (by decide)]
      decide +kernel
  exact ⟨by simpa only [IntRun, posit_exactInt_neg] using run, run⟩

end Silmaril.Proofs.Numeric.Approx.Integer
