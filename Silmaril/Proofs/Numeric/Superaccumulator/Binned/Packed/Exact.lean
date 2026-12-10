module

public import Silmaril.Numeric.Superaccumulator.Binned.Packed.Defs
import Silmaril.Numeric.Superaccumulator.Binned.Thms
import Mathlib.Tactic.Ring

/-! Relate the integer-only path to signed IEEE values, including rejection. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric.Superaccumulator.Binned
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange}

theorem unpack_fits (x : Binary F) (t : Term) (h : unpack? x = some t) :
    t.Fits (lastIndex F) F.fmt.prec := by
  have he : x.fields.exp < 2 ^ F.w := Nat.mod_lt _ (by positivity)
  have hf : x.fields.frac < 2 ^ F.t := Nat.mod_lt _ (by positivity)
  by_cases hi : x.fields.exp = F.expMax
  · simp [unpack?, hi] at h
  simp only [unpack?, hi, ↓reduceIte, Option.some.injEq] at h
  subst t
  constructor
  · change x.fields.exp - 1 ≤ F.expMax - 2
    unfold Interchange.expMax at hi ⊢
    omega
  · change _ < 2 ^ (F.t + 1)
    rw [pow_succ]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega

theorem product_fits (x y : Binary F) (t : Term) (h : product? x y = some t) :
    t.Fits (lastIndex F + lastIndex F) (F.fmt.prec + F.fmt.prec) := by
  cases hx : unpack? x <;> cases hy : unpack? y <;> simp [product?, hx, hy] at h
  subst t
  exact fits_product (unpack_fits _ _ hx) (unpack_fits _ _ hy)

theorem unpack_exact (x : Binary F) :
    (unpack? x).map (fun t => (t.grid : ℚ) * quantum F) = finiteValue? x := by
  by_cases hi : x.fields.exp = F.expMax
  · simp only [unpack?, finiteValue?, Binary.datum, Interchange.decode, hi, ↓reduceIte]
    by_cases hf : x.fields.frac = 0 <;> simp [hf]
  simp only [unpack?, finiteValue?, Binary.datum, Interchange.decode, hi, ↓reduceIte,
    Option.map_some, Term.grid, quantum, Std.signed]
  by_cases hz : x.fields.exp = 0
  · cases x.fields.sign <;> simp [hz]
  · have he : (x.fields.exp : ℤ) - 1 = (↑(x.fields.exp - 1) : ℤ) := by omega
    simp only [hz, ↓reduceIte, he, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    cases x.fields.sign <;> simp [mul_assoc, -neg_add_rev]

theorem product_exact (x y : Binary F) :
    (product? x y).map (fun t => (t.grid : ℚ) * quantum F ^ 2) =
      exactProduct? (x, y) := by
  unfold product? exactProduct?
  rw [← unpack_exact x, ← unpack_exact y]
  cases unpack? x <;> cases unpack? y <;> simp [grid_product]
  ring

private theorem collect_exact {α : Type} (unit : ℚ) (f : α → Option Term) (v : α → Option ℚ)
    (hf : ∀ x, (f x).map (fun t => (t.grid : ℚ) * unit) = v x) (xs : List α) :
    (collect? f xs).map (scaled unit) = (xs.mapM v).map List.sum := by
  rw [collect_eq]
  induction xs with
  | nil => simp [scaled, grid_reduce]
  | cons x xs ih =>
    simp only [List.mapM_cons, ← hf x]
    cases f x <;> cases ht : xs.mapM f <;> cases hv : xs.mapM v <;>
      simp [ht, hv, reduce_cons, scaled, grid_add] at ih ⊢
    rw [add_mul, ih, add_comm]

theorem sum_exact (xs : List (Binary F)) :
    (sum? xs).map (scaled (quantum F)) = (xs.mapM finiteValue?).map List.sum := by
  exact collect_exact _ _ _ unpack_exact xs

theorem dot_exact (xs : List (Binary F × Binary F)) :
    (dot? xs).map (scaled (quantum F ^ 2)) = (xs.mapM exactProduct?).map List.sum := by
  exact collect_exact (quantum F ^ 2) (fun xy : Binary F × Binary F => product? xy.1 xy.2)
    exactProduct? (fun xy => product_exact xy.1 xy.2) xs

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
