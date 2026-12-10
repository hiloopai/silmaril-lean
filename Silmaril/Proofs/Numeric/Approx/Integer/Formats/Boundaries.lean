module

public import Silmaril.Proofs.Numeric.Approx.Integer.Formats.Conversion

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Ieee754 Ieee754.Std

theorem binary_exactIntRange (F : Interchange) (he : F.fmt.prec ≤ F.fmt.emax) :
    ExactIntRange (Binary F) (2 ^ F.fmt.prec : ℕ) (2 ^ F.fmt.prec : ℕ) := by
  apply floating_exactIntRange (f := .binary F.fmt) rfl
  · simp only [Floating.qmin, Floating.binary, BinFormat.emin]
    have := F.fmt.two_le_prec
    omega
  · simp only [Floating.qmax, Floating.binary]
    omega

private theorem collision {α : Type*} [GeneralView α] {c : ℤ → Option α} {a b : ℤ}
    (h : RoundTrips c a) (hne : a ≠ b) (he : c a = c b) : IntCollision c a b :=
  ⟨hne, a, h, by rw [observeInt, ← he]; exact h⟩

theorem binary_boundary (F : Interchange) (he : F.fmt.prec ≤ F.fmt.emax) :
    let c := binaryInt F .nearestTiesToEven
    let n : ℤ := (2 ^ F.fmt.prec : ℕ)
    IntCollision c n (n + 1) ∧ IntCollision c (-n) (-(n + 1)) := by
  dsimp only
  have rt (z : ℤ) (hz : z.natAbs ≤ 2 ^ F.fmt.prec) :=
    (binary_roundTrips F .nearestTiesToEven z).mpr
      ((binary_exactInt_iff F z).mpr (F.fmt.integerExact_of_le he hz))
  constructor
  · apply collision (rt _ le_rfl) (by omega)
    simpa [binaryInt, Std.signed] using (Binary.ofRatWith_boundary_collision he false).symm
  · apply collision (rt _ (by simp only [Int.natAbs_neg, Int.natAbs_natCast, le_refl])) (by omega)
    simpa [binaryInt, Std.signed] using (Binary.ofRatWith_boundary_collision he true).symm

theorem decimal_boundary (F : DecimalFormat) :
    let c := decimalInt F .nearestTiesToEven
    let n : ℤ := F.limit
    IntCollision c n (n + 1) ∧ IntCollision c (-n) (-(n + 1)) := by
  dsimp only
  have rt (z : ℤ) (hz : z.natAbs ≤ F.limit) :=
    (decimal_roundTrips F .nearestTiesToEven z).mpr
      (floating_small (f := .decimal F) rfl (by cases F <;> decide) (by cases F <;> decide) hz)
  constructor
  · apply collision (rt _ le_rfl) (by omega)
    cases F <;> decide +kernel
  · apply collision (rt _ (by omega)) (by omega)
    cases F <;> decide +kernel

theorem decimal_unique_radius (F : DecimalFormat) (r : ℕ) :
    (∀ a : ℤ, a.natAbs ≤ r → CollisionFree (decimalInt F .nearestTiesToEven) a) ↔
      r < F.limit := by
  constructor
  · intro h
    by_contra! hr
    exact ((collisionFree_iff _).mp (h F.limit hr)).2 _ (decimal_boundary F).1
  · exact fun h a ha => decimal_collisionFree F _ (ha.trans_lt h)

end Silmaril.Proofs.Numeric.Approx.Integer
