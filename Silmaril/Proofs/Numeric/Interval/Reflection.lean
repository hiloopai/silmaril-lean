module

public import Silmaril.Numeric.Ieee754.Thms

public section

namespace Silmaril.Proofs.Numeric.Interval.Reflection

open Silmaril.Numeric.Ieee754

variable {F : Std.Interchange}

theorem datum_neg (x : Binary F) : (-x).datum = x.datum.neg := by
  simp only [Binary.datum, Binary.fields_neg, Std.Interchange.decode]
  split_ifs <;> rfl

private theorem neg_signed (s : Bool) (m : ℚ) : Std.signed (!s) m = -Std.signed s m := by
  cases s <;> simp [Std.signed]

private theorem reflect_grid (g : Std.Grid) (s : Bool) (m : ℚ) :
    g.roundMagQ .towardPositive (!s) m = g.roundMagQ .towardNegative s m := by
  cases s <;> rfl

private theorem reflect_encode (s : Bool) (r : ℚ) :
    F.encode (.fin (!s) r) = { F.encode (.fin s r) with sign := !(F.encode (.fin s r)).sign } := by
  simp only [Std.Interchange.encode]
  split_ifs <;> rfl

theorem reflect_num (s : Bool) (m : ℚ) :
    let up := Binary.deliver F .towardPositive (.num (!s) m)
    let down := Binary.deliver F .towardNegative (.num s m)
    up.value = -down.value ∧ up.flags = down.flags := by
  constructor
  · apply (Binary.fields_inj _ _).mp
    rw [Binary.fields_neg, Binary.fields_deliver, Binary.fields_deliver]
    simp only [Std.deliverQ, Std.roundQ, reflect_grid]
    split
    · cases s
      · exact reflect_encode false _
      · rfl
    · exact reflect_encode s _
  · simp only [Binary.deliver, Std.deliverQ, Std.roundQ, reflect_grid]

private theorem signed_reflect (q : ℚ) (z : Bool) :
    let up := Binary.deliver F .towardPositive (Std.ofSigned (-q) (!z))
    let down := Binary.deliver F .towardNegative (Std.ofSigned q z)
    up.value = -down.value ∧ up.flags = down.flags := by
  by_cases h : q = 0
  · subst q
    simpa [Std.ofSigned] using reflect_num (F := F) z 0
  have hs : decide (-q < 0) = !(decide (q < 0)) := by
    rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.mpr h.le]
  simpa only [Std.ofSigned, neg_eq_zero, h, ↓reduceIte, hs, abs_neg] using
    reflect_num (F := F) (decide (q < 0)) |q|

theorem reflected_add {x y : Binary F} {a b : Bool} {m n : ℚ}
    (hx : x.datum = .fin a m) (hy : y.datum = .fin b n) :
    let up := Binary.addWith .towardPositive (-x) (-y)
    let down := Binary.addWith .towardNegative x y
    up.value = -down.value ∧ up.flags = down.flags := by
  have hz : Std.sumZeroSign .towardPositive (!a) (!b) = !(Std.sumZeroSign .towardNegative a b) := by
    cases a <;> cases b <;> rfl
  simp only [Binary.addWith, datum_neg, hx, hy, Std.Datum.neg]
  have he (mode : RoundingMode) (s t : Bool) :
      Std.exactAdd mode (.fin s m) (.fin t n) =
        Std.ofSigned (Std.signed s m + Std.signed t n) (Std.sumZeroSign mode s t) := rfl
  simp only [he, neg_signed, ← neg_add, hz]
  exact signed_reflect _ _

end Silmaril.Proofs.Numeric.Interval.Reflection
