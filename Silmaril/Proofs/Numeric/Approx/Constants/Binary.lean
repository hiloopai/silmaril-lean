module

public import Silmaril.Numeric.Approx.Constants.Defs
import Silmaril.Proofs.Numeric.Approx.Constants.Distance
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms

/-! # From two rational IEEE roundings to the real rounding specification -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {i : Interval} {x : ℝ} {f : BinFormat}

theorem grid_best (hx : i.Contains x) (h : i.BinaryOK f)
    (s : Bool) {q : ℚ} (hq : f.grid.Rep q) :
    CloserIfDistinct x (i.magnitude f) (Std.signed s q) := by
  have endpoint (t : ℚ) (ht : 0 ≤ t) :
      |Precision.nearest f false t - t| ≤ |Std.signed s q - t| :=
    (Precision.nearest_le (f.grid.roundMagQ_spec f.one_le_prec _ false ht) hq).trans
      (signed_le s ht (Grid.rep_nonneg hq))
  apply closer (r := i.magnitude f) hx (endpoint _ h.1)
  rw [h.2.2.2]
  exact endpoint _ (h.1.trans h.2.1.le)

-- Real and rational grid points have exactly the same integer witnesses.
private theorem cast_rep {g : Grid} {q : ℚ} (h : g.Rep q) : g.Rep (q : ℝ) := by
  obtain ⟨n, e, hn, he, rfl⟩ := h
  exact ⟨n, e, hn, he, by push_cast; rfl⟩

private theorem rational_rep {g : Grid} {z : ℝ} (h : g.Rep z) :
    ∃ q : ℚ, g.Rep q ∧ (q : ℝ) = z := by
  obtain ⟨n, e, hn, he, rfl⟩ := h
  exact ⟨n * 2 ^ e, ⟨n, e, hn, he, rfl⟩, by push_cast; rfl⟩

private theorem real_nearest_le {g : Grid} {z r : ℝ}
    (h : g.RoundMag .nearestTiesToEven false x z) (hr : g.Rep r) :
    |z - x| ≤ |r - x| := by
  obtain ⟨d, u, hd, hu, rfl⟩ := h
  exact pick_le _ hd.2.1 hu.2.1 ((le_total r x).imp (hd.2.2 r hr) (hu.2.2 r hr))

theorem grid_rounded (hx : i.Contains x) (h : i.BinaryOK f) :
    f.grid.RoundMag .nearestTiesToEven false x (i.magnitude f : ℝ) := by
  have hx0 : 0 ≤ x := (Rat.cast_nonneg.mpr h.1).trans hx.1.le
  obtain ⟨z, hz⟩ : ∃ z, f.grid.RoundMag .nearestTiesToEven false x z :=
    ⟨_, f.grid.roundMag_floor_ceil f.one_le_prec _ false hx0⟩
  obtain ⟨q, hq, rfl⟩ := rational_rep hz.rep
  have hr : f.grid.Rep (i.magnitude f) :=
    (f.grid.roundMagQ_spec f.one_le_prec _ false h.1).rep
  by_cases he : q = i.magnitude f
  · rwa [he] at hz
  · exact ((grid_best hx h false hq he).not_ge (real_nearest_le hz (cast_rep hr))).elim

theorem binary_spec (hx : i.Contains x) {F : Interchange} {a : Binary F}
    (ha : i.binary? F = some a) : BinaryCorrect i x a := by
  unfold Interval.binary? at ha
  split at ha
  · rename_i h
    cases Option.some.inj ha
    have hm : |i.lo| ≤ F.fmt.maxFinite := by
      rw [abs_of_nonneg h.1]
      exact h.2.1.le.trans h.2.2.1
    have hd : (Binary.ofRatWith (F := F) .nearestTiesToEven i.lo).value.datum =
        .fin false (i.magnitude F.fmt) := by
      simpa [Interval.magnitude, abs_of_nonneg h.1, not_lt.mpr h.1] using
        (Precision.ofRatWith_error (F := F) i.lo hm).1
    refine ⟨hd, grid_rounded hx h, error hx _, nearest_of_datum Binary.datum (fun _ => rfl) hd ?_⟩
    exact fun _ s _ hb => grid_best hx h s (Precision.datum_finite hb).1
  · contradiction

end Silmaril.Proofs.Numeric.Approx.Constants
