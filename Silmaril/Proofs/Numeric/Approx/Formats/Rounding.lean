module

public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Numeric.FixedPoint.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Proofs.Numeric.Approx.Formats.Encoding
import Silmaril.Proofs.Numeric.Approx.Formats.Values

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

/-- Transport the magnitude error to the signed rational, including rounded zeros. -/
private theorem signed_budget {f : BinFormat} {q r : ℚ} {d : Datum}
    (h : d = .fin (decide (q < 0)) r ∧ |r - abs q| ≤ Precision.errorBound f |q|) :
    ∃ v : ℚ, toValue d = Value.finite v ∧ |v - q| ≤ Precision.errorBound f |q| := by
  refine ⟨Std.signed (decide (q < 0)) r, by rw [h.1, toValue_fin], ?_⟩
  have he := Precision.signed_error (decide (q < 0)) |q| r
  rw [show Ieee754.signed (decide (q < 0)) |q| = q from sign_abs q] at he
  exact he.le.trans h.2

theorem binary_error (F : Interchange) :
    ErrorContract (fun q => some (Binary.ofRatWith (F := F) .nearestTiesToEven q).value)
      (fun q => |q| ≤ F.fmt.maxFinite) id (fun q => Precision.errorBound F.fmt |q|) := by
  intro q h
  obtain ⟨v, hv, he⟩ := signed_budget (Precision.ofRatWith_error q h)
  exact ⟨_, v, rfl, hv, he⟩

theorem roundQ_error (f : BinFormat) (tin : TininessDetection) :
    ErrorContract (fun q => some (roundQ f tin .nearestTiesToEven (decide (q < 0)) |q|).1)
      (fun q => |q| ≤ f.maxFinite) id (fun q => Precision.errorBound f |q|) := by
  intro q h
  have hs := roundQ_spec f tin .nearestTiesToEven (decide (q < 0)) (abs_nonneg q)
  obtain ⟨v, hv, he⟩ := signed_budget (Precision.finite_error (abs_nonneg q) h hs)
  exact ⟨_, v, rfl, hv, he⟩

theorem rescale_error (F G : FixedPoint.Format) (mode : RoundingMode)
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway) :
    ErrorContract (fun x : FixedPoint.Number F => x.rescale? G mode)
      (fun x => G.storage.minValue ≤ G.roundedRaw mode x.toRat ∧
        G.roundedRaw mode x.toRat ≤ G.storage.maxValue)
      FixedPoint.Number.toRat (fun _ => G.step / 2) := by
  intro x h
  have hn : x.rescale? G mode ≠ none := by
    rw [ne_eq, FixedPoint.Number.rescale?_eq_none_iff]
    exact not_or.mpr ⟨not_lt.mpr h.1, not_lt.mpr h.2⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨y, y.toRat, hy, rfl, FixedPoint.Number.rescale?_nearest_error hm hy⟩

end Silmaril.Proofs.Numeric.Approx.Formats
