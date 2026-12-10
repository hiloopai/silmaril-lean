module

public import Silmaril.Numeric.Approx.Formats.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Numeric.Ieee754.Std.CoreBridge
import Silmaril.Numeric.Ieee754.X87Extended80.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

@[simp] theorem toValue_fin (s : Bool) (m : ℚ) :
    toValue (Datum.fin s m) = Value.finite (Std.signed s m) := rfl

@[simp] theorem toValue_neg_inf : toValue (Datum.inf true) = .num (⊥ : EReal) := rfl
@[simp] theorem toValue_pos_inf : toValue (Datum.inf false) = .num (⊤ : EReal) := rfl
@[simp] theorem toValue_nan (s : Bool) : toValue (Datum.nan s) = .nan := rfl

theorem datum_finite_iff (d : Datum) (r : ℝ) :
    toValue d = Value.finite r ↔ ∃ s m, d = .fin s m ∧ (Std.signed s m : ℝ) = r := by
  rcases d with s | (_ | _) | ⟨s, m⟩ <;>
    simp [Value.finite]

theorem datum_orderedEq (a b : Datum) : OrderedEq a b ↔ a.compareValue b = some .eq := by
  rcases a with s | (_ | _) | ⟨s, m⟩ <;> rcases b with t | (_ | _) | ⟨t, n⟩ <;>
    simp [OrderedEq, Value.ordered, Value.finite,
      Datum.compareValue]

theorem datum_orderedLT (a b : Datum) : OrderedLT a b ↔ a.compareValue b = some .lt := by
  rcases a with s | (_ | _) | ⟨s, m⟩ <;> rcases b with t | (_ | _) | ⟨t, n⟩ <;>
    simp [OrderedLT, Value.ordered, Value.finite,
      Datum.compareValue, compare_lt_iff_lt]

theorem ofRaw?_eq_some_iff (x : X87Extended80) (y : Supported80) :
    Supported80.ofRaw? x = some y ↔ x = y.raw := by
  cases y with
  | mk raw valid =>
    unfold Supported80.ofRaw?
    split <;> simp_all
    exact fun h => valid (h ▸ ‹x.canonical? = none›)

theorem ofRaw?_eq_none_iff (x : X87Extended80) :
    Supported80.ofRaw? x = none ↔ x.classify = .unnormal ∨
      x.classify = .pseudoInfinity ∨ x.classify = .pseudoNaN := by
  rw [← x.canonical?_eq_none_iff]
  unfold Supported80.ofRaw?
  split <;> simp_all

theorem supported_isNaN (x : Supported80) :
    IsNaN x ↔ x.raw.classify = .quietNaN ∨ x.raw.classify = .signalingNaN := by
  have hv := x.valid
  change toValue x.raw.datum = .nan ↔ _
  unfold X87Extended80.canonical? X87Extended80.classify at hv
  unfold X87Extended80.datum X87.decode X87Extended80.classify
  cases hc : X87.classify x.raw.fields <;> simp [hc, Value.finite] at hv ⊢
  cases x.raw.fields.sign <;> simp

private theorem value?_iff (d : Datum) (q : ℚ) :
    toValue d = Value.finite q ↔ CoreBridge.datumValue? d = some q := by
  rcases d with s | (_ | _) | ⟨s, m⟩ <;> simp [CoreBridge.datumValue?, Value.finite]

theorem f32_finite_iff (x : F32) (q : ℚ) : toValue x = Value.finite q ↔ x.toRat? = some q := by
  rw [F32.toRat?_eq_std]
  exact value?_iff (Interchange.binary32.decode x.toStd) q

theorem f64_finite_iff (x : F64) (q : ℚ) : toValue x = Value.finite q ↔ x.toRat? = some q := by
  rw [F64.toRat?_eq_std]
  exact value?_iff (Interchange.binary64.decode x.toStd) q

end Silmaril.Proofs.Numeric.Approx.Formats
