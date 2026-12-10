module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Proofs.Numeric.Ieee754.Binary
import Mathlib.Tactic.Linarith

/-! Signed delivery and absolute error on the finite interchange grid. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Binary

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable (F : Interchange)

theorem neg_deliver_rne (x : ℚ) :
    -(Binary.deliver F .nearestTiesToEven (.num false x)).value =
      (Binary.deliver F .nearestTiesToEven (.num true x)).value := by
  apply Function.LeftInverse.injective (ofFields_fields F)
  rw [fields_neg, fields_deliver, fields_deliver]
  let r := Precision.nearest F.fmt false |x|
  let d := fun s => if F.fmt.maxFinite < r then Datum.inf s else .fin s r
  change { F.encode (d false) with sign := !(F.encode (d false)).sign } = F.encode (d true)
  unfold d
  split_ifs
  · rfl
  · simp only [Interchange.encode]
    split_ifs <;> rfl

theorem quantum_error {neg : Bool} {x r : ℚ} {mode : RoundingMode}
    (hx : 0 ≤ x) (hr : F.fmt.grid.RoundMag mode neg x r) :
    |r - x| ≤ (2 : ℚ) ^ F.fmt.grid.qexpQ x := by
  let g := F.fmt.grid
  obtain ⟨d, u, hd, hu, h⟩ := hr.bounds
  have hl := hd.2.1
  have hh := hu.2.1
  have gap : u - d ≤ (2 : ℚ) ^ g.qexpQ x := by
    rcases hx.lt_or_eq with hp | rfl
    · rw [hd.unique (g.isDown_floor F.fmt.one_le_prec hp),
        hu.unique (g.isUp_ceil F.fmt.one_le_prec hp), g.qexpQ_eq hp]
      let q := (2 : ℚ) ^ g.qexp x
      have hceil : (⌈x / q⌉₊ : ℚ) ≤ (⌊x / q⌋₊ : ℚ) + 1 := by
        exact_mod_cast Nat.ceil_le_floor_add_one (x / q)
      have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ q by unfold q; positivity)
      rw [add_mul, one_mul] at hmul
      exact sub_le_iff_le_add'.mpr hmul
    · rw [hd.unique g.isDown_zero, hu.unique g.isUp_zero, sub_self]
      positivity
  change |r - x| ≤ (2 : ℚ) ^ g.qexpQ x
  rcases h with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith only [hl, hh, gap]

theorem signed_quantum_error {neg : Bool} {x : ℚ} {mode : RoundingMode}
    {res : Datum} {fl : Flags} (hx : 0 ≤ x) (hm : x ≤ F.fmt.maxFinite)
    (hs : RoundSpec F.fmt .afterRounding mode neg x res fl) :
    ∃ r, res = .fin neg r ∧ |Std.signed neg r - Std.signed neg x| ≤
      (2 : ℚ) ^ F.fmt.grid.qexpQ x := by
  obtain ⟨r, hr, hd⟩ := in_range F hm hs
  exact ⟨r, hd, (Precision.signed_error neg x r).le.trans (quantum_error F hx hr)⟩

end Silmaril.Proofs.Numeric.Ieee754.Binary
