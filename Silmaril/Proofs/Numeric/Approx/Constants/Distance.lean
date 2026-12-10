module

public import Silmaril.Numeric.Approx.Constants.Defs
import Mathlib.Tactic.Linarith
import Silmaril.Numeric.Approx.Formats.Thms

/-! # Strict interior of a one-dimensional rounding cell -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Ieee754.Std

variable {i : Interval} {x : ℝ} {r s : ℚ}

theorem error (hx : i.Contains x) (r : ℚ) : |(r : ℝ) - x| < (i.error r : ℝ) := by
  have hl : r - i.lo ≤ i.error r := (le_abs_self _).trans (le_max_left _ _)
  have hu : -(r - i.hi) ≤ i.error r := (neg_le_abs _).trans (le_max_right _ _)
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

-- On the line the bisector of distinct sites is a single point.
private theorem left_closer {r s x u : ℝ} (hrs : r < s) (hx : x < u)
    (hu : |r - u| ≤ |s - u|) : |r - x| < |s - x| := by
  have h : u < s := by
    by_contra! hh
    rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hu
    linarith [neg_le_abs (r - u)]
  rw [abs_of_pos (sub_pos.mpr h)] at hu
  rw [abs_of_pos (sub_pos.mpr (hx.trans h)), abs_lt]
  constructor <;> linarith [neg_le_abs (r - u)]

theorem closer (hx : i.Contains x) (hl : |r - i.lo| ≤ |s - i.lo|)
    (hu : |r - i.hi| ≤ |s - i.hi|) : CloserIfDistinct x r s := by
  intro hne
  rcases lt_or_gt_of_ne hne with hs | hs
  · have hh : |(r : ℝ) - i.lo| ≤ |(s : ℝ) - i.lo| := by exact_mod_cast hl
    have he : |-(r : ℝ) - -(i.lo : ℝ)| ≤ |-(s : ℝ) - -(i.lo : ℝ)| := by
      simpa only [neg_sub_neg, abs_sub_comm] using hh
    simpa only [neg_sub_neg, abs_sub_comm] using
      left_closer (neg_lt_neg (Rat.cast_lt.mpr hs)) (neg_lt_neg hx.1) he
  · apply left_closer (Rat.cast_lt.mpr hs) hx.2
    exact_mod_cast hu

theorem signed_le (sign : Bool) {x s : ℚ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    |s - x| ≤ |signed sign s - x| := by
  cases sign
  · exact le_rfl
  · change |s - x| ≤ |-s - x|
    rw [abs_of_nonpos (by linarith : -s - x ≤ 0), abs_le]
    constructor <;> linarith

-- Works over real binary brackets and rational decimal brackets alike.
theorem pick_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (even : Prop) [Decidable even] {x d u c : K}
    (hd : d ≤ x) (hu : x ≤ u) (hc : c ≤ d ∨ u ≤ c) :
    |pick .nearestTiesToEven false even x d u - x| ≤ |c - x| := by
  have hh : min (x - d) (u - x) ≤ |c - x| := by
    rcases hc with hl | hr
    · exact (min_le_left _ _).trans ((sub_le_sub_left hl x).trans (by rw [abs_sub_comm]; exact le_abs_self _))
    · exact (min_le_right _ _).trans ((sub_le_sub_right hr x).trans (le_abs_self _))
  apply le_trans _ hh
  simp only [pick, pickBy]
  split_ifs <;> rw [le_min_iff, abs_le, abs_le] <;> constructor <;> constructor <;> linarith

open Silmaril.Numeric.Approx

variable {α β : Type*} [GeneralView α] [GeneralView β] {a : α}

theorem nearest_of_datum (decode : α → Datum) (view : ∀ b, toValue b = toValue (decode b))
    (ha : decode a = .fin false r)
    (best : ∀ b sign q, decode b = .fin sign q → CloserIfDistinct x r (signed sign q)) :
    NearestValue x a r := by
  refine ⟨by rw [view, ha]; rfl, ?_⟩
  rintro y ⟨b, hb⟩ hy
  rw [view, Formats.datum_finite_iff] at hb
  obtain ⟨sign, q, hd, rfl⟩ := hb
  exact best b sign q hd (fun h => hy (by rw [h]))

theorem nearest_map (h : NearestValue x a r) (e : α ≃ β)
    (view : ∀ b, toValue (e b) = toValue b) : NearestValue x (e a) r := by
  refine ⟨(view a).trans h.value, ?_⟩
  rintro y ⟨b, hb⟩
  apply h.best
  exact ⟨e.symm b, by rw [← view, e.apply_symm_apply, hb]⟩

end Silmaril.Proofs.Numeric.Approx.Constants
