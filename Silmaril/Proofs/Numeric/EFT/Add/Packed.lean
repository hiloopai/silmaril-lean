module

public import Silmaril.Numeric.EFT.Add.Defs
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Proofs.Numeric.EFT.Add.Grid

/-! Signed finite rounding and range for packed addition and subtraction. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Add

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std Silmaril.Numeric.EFT.Add

variable {F : Interchange} {a b : Binary F} {x y r : ℚ}

private theorem unpack (ha : value? a = some x) :
    ∃ s m, a.datum = .fin s m ∧ Std.signed s m = x := by
  unfold value? at ha
  split at ha
  · rename_i s m hd
    exact ⟨s, m, hd, Option.some.inj ha⟩
  · contradiction

private theorem abs_signed (s : Bool) {m : ℚ} (h : 0 ≤ m) : |Std.signed s m| = m := by
  cases s <;> simp [Std.signed, abs_of_nonneg h]

theorem value_spec (ha : value? a = some x) :
    F.fmt.grid.Rep |x| ∧ |x| ≤ F.fmt.maxFinite := by
  obtain ⟨s, m, hd, rfl⟩ := unpack ha
  obtain ⟨hr, hm⟩ := Precision.datum_finite hd
  rw [abs_signed s (Grid.rep_nonneg hr)]
  exact ⟨hr, hm⟩

/-- The sign of an exact zero depends on the two operands. Keep it until
delivery, then forget it only in the signed rational interpretation. -/
private theorem signed_delivery (x : ℚ) (z : Bool) :
    let a := (Binary.deliver F .nearestTiesToEven (ofSigned x z)).value
    (∀ r, value? a = some r → Rounded F.fmt x r) ∧
      (|x| ≤ F.fmt.maxFinite → ∃ r, value? a = some r) := by
  let s := if x = 0 then z else decide (x < 0)
  have hs : ofSigned x z = .num s |x| := by
    by_cases h : x = 0 <;> simp [ofSigned, s, h]
  have hx : Std.signed s |x| = x := by
    by_cases h : x = 0
    · simp [Std.signed, h]
    · by_cases hn : x < 0
      · simp [Std.signed, s, h, hn, abs_of_neg hn]
      · simp [Std.signed, s, h, hn, abs_of_nonneg (le_of_not_gt hn)]
  rw [hs]
  have hd := Binary.deliver_spec (F := F) .nearestTiesToEven (.num s |x|)
  simp only [Deliver, abs_abs] at hd
  constructor
  · intro r hr
    obtain ⟨m, _, hm, _, he, _⟩ := hd
    have hm' : F.fmt.grid.RoundMag .nearestTiesToEven s |x| m := by simpa using hm
    rw [value?, he] at hr
    split_ifs at hr
    · contradiction
    · have heq : Std.signed s m = r := Option.some.inj hr
      subst r
      have habs := abs_signed s (Grid.rep_nonneg hm'.rep)
      constructor
      · rw [habs]
        exact hm'
      · rw [habs]
        have h : |Std.signed s |x| - Std.signed s m| = abs (|x| - m) :=
          Precision.signed_error s m |x|
        rwa [hx] at h
  · intro h
    rw [value?, (Precision.finite_error (abs_nonneg x) h hd).1]
    exact ⟨_, rfl⟩

theorem add_spec (ha : value? a = some x) (hb : value? b = some y) :
    (∀ r, value? (a + b) = some r → Rounded F.fmt (x + y) r) ∧
      (|x + y| ≤ F.fmt.maxFinite → ∃ r, value? (a + b) = some r) := by
  obtain ⟨s, m, hd, rfl⟩ := unpack ha
  obtain ⟨t, n, he, rfl⟩ := unpack hb
  rw [← Binary.addWith_rne, Binary.addWith, hd, he]
  exact signed_delivery _ (sumZeroSign .nearestTiesToEven s t)

theorem sub_spec (ha : value? a = some x) (hb : value? b = some y) :
    (∀ r, value? (a - b) = some r → Rounded F.fmt (x - y) r) ∧
      (|x - y| ≤ F.fmt.maxFinite → ∃ r, value? (a - b) = some r) := by
  obtain ⟨s, m, hd, rfl⟩ := unpack ha
  obtain ⟨t, n, he, rfl⟩ := unpack hb
  have ht : -Std.signed t n = Std.signed (!t) n := by cases t <;> simp [Std.signed]
  rw [← Binary.subWith_rne, Binary.subWith, hd, he, sub_eq_add_neg, ht]
  exact signed_delivery _ (sumZeroSign .nearestTiesToEven s (!t))

theorem add_exact (ha : value? a = some x) (hb : value? b = some y)
    (hr : F.fmt.grid.Rep |x + y|) (hm : |x + y| ≤ F.fmt.maxFinite) :
    value? (a + b) = some (x + y) := by
  obtain ⟨r, h⟩ := (add_spec ha hb).2 hm
  rwa [fixed ((add_spec ha hb).1 r h) hr] at h

theorem sub_exact (ha : value? a = some x) (hb : value? b = some y)
    (hr : F.fmt.grid.Rep |x - y|) (hm : |x - y| ≤ F.fmt.maxFinite) :
    value? (a - b) = some (x - y) := by
  obtain ⟨r, h⟩ := (sub_spec ha hb).2 hm
  rwa [fixed ((sub_spec ha hb).1 r h) hr] at h

end Silmaril.Proofs.Numeric.EFT.Add
