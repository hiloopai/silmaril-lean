module

public import Silmaril.Numeric.EFT.Add.Defs
import Silmaril.Proofs.Numeric.EFT.Add.Grid
import Silmaril.Proofs.Numeric.EFT.Add.Packed
import Silmaril.Proofs.Numeric.EFT.Add.Transform

/-! Nearest-even error-free addition on packed interchange words. -/

public section

namespace Silmaril.Numeric.EFT.Add

open Ieee754

variable {F : Std.Interchange} {a b : Binary F} {x y s v : ℚ}

theorem value_spec (ha : value? a = some x) :
    F.fmt.grid.Rep |x| ∧ |x| ≤ F.fmt.maxFinite :=
  Proofs.Numeric.EFT.Add.value_spec ha

theorem add_rounded (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a + b) = some s) : Rounded F.fmt (x + y) s :=
  (Proofs.Numeric.EFT.Add.add_spec ha hb).1 s hs

theorem sub_rounded (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a - b) = some s) : Rounded F.fmt (x - y) s :=
  (Proofs.Numeric.EFT.Add.sub_spec ha hb).1 s hs

theorem add_finite_of_le (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x + y| ≤ F.fmt.maxFinite) : ∃ s, value? (a + b) = some s :=
  (Proofs.Numeric.EFT.Add.add_spec ha hb).2 hm

theorem sub_finite_of_le (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x - y| ≤ F.fmt.maxFinite) : ∃ s, value? (a - b) = some s :=
  (Proofs.Numeric.EFT.Add.sub_spec ha hb).2 hm

theorem add_exact (ha : value? a = some x) (hb : value? b = some y)
    (hr : F.fmt.grid.Rep |x + y|) (hm : |x + y| ≤ F.fmt.maxFinite) :
    value? (a + b) = some (x + y) :=
  Proofs.Numeric.EFT.Add.add_exact ha hb hr hm

theorem sub_exact (ha : value? a = some x) (hb : value? b = some y)
    (hr : F.fmt.grid.Rep |x - y|) (hm : |x - y| ≤ F.fmt.maxFinite) :
    value? (a - b) = some (x - y) :=
  Proofs.Numeric.EFT.Add.sub_exact ha hb hr hm

theorem Rounded.nearest {f : Std.BinFormat} (hr : Rounded f x s) (hy : f.grid.Rep |y|) :
    |x - s| ≤ |x - y| :=
  Proofs.Numeric.EFT.Add.near hr hy

/-- Signed Sterbenz subtraction, including gradual underflow. -/
theorem sub_exact_of_close (ha : value? a = some x) (hb : value? b = some y)
    (hx : |x - y| ≤ |x|) (hy : |x - y| ≤ |y|) : value? (a - b) = some (x - y) := by
  apply sub_exact ha hb _ (hx.trans (value_spec ha).2)
  rw [sub_eq_add_neg] at hx hy ⊢
  exact Proofs.Numeric.EFT.Add.cancel_rep (value_spec ha).1 (by simpa using (value_spec hb).1)
    hx (by simpa using hy)

/-- No subtraction range or exactness premise is needed in magnitude order. -/
theorem recover_exact (ha : value? a = some x) (hb : value? b = some y)
    (ho : |y| ≤ |x|) (hs : value? (a + b) = some s) :
    value? (a + b - a) = some (s - x) := by
  obtain ⟨hr, hm⟩ := Proofs.Numeric.EFT.Add.recover (value_spec ha).1 (value_spec hb).1
    (add_rounded ha hb hs) ho
  exact sub_exact hs ha hr (hm.trans (value_spec ha).2)

/-- The high word is definitionally a + b. Only that rounded sum must be finite. -/
theorem fastTwoSum_exact (ha : value? a = some x) (hb : value? b = some y)
    (ho : |y| ≤ |x|) (hs : value? (a + b) = some s) :
    value? (fastTwoSum a b).lo = some (x + y - s) :=
  Proofs.Numeric.EFT.Add.fastTwoSum_exact ha hb ho hs

/-- No magnitude order. The virtual addend must be finite but can be inexact. -/
theorem twoSum_exact (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a + b) = some s) (hv : value? (a + b - a) = some v) :
    value? (twoSum a b).lo = some (x + y - s) :=
  Proofs.Numeric.EFT.Add.twoSum_exact ha hb hs hv

theorem fastTwoSum_spec (ha : value? a = some x) (hb : value? b = some y)
    (ho : |y| ≤ |x|) (hs : value? (a + b) = some s) : (fastTwoSum a b).Exact (x + y) :=
  ⟨s, hs, add_rounded ha hb hs, fastTwoSum_exact ha hb ho hs⟩

theorem twoSum_spec (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a + b) = some s) (hv : value? (a + b - a) = some v) :
    (twoSum a b).Exact (x + y) :=
  ⟨s, hs, add_rounded ha hb hs, twoSum_exact ha hb hs hv⟩

/-- Sufficient input-only range for ordered operands. -/
theorem fastTwoSum_of_le (ha : value? a = some x) (hb : value? b = some y)
    (ho : |y| ≤ |x|) (hm : |x + y| ≤ F.fmt.maxFinite) : (fastTwoSum a b).Exact (x + y) := by
  obtain ⟨s, hs⟩ := add_finite_of_le ha hb hm
  exact fastTwoSum_spec ha hb ho hs

/-- A conservative input-only range that also protects the first subtraction. -/
theorem twoSum_of_le (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x| + |y| ≤ F.fmt.maxFinite) : (twoSum a b).Exact (x + y) :=
  Proofs.Numeric.EFT.Add.twoSum_of_le ha hb hm

/-- Both components are finite and their real sum equals the real input sum. -/
theorem Sum.Exact.real {z : Sum F} (hz : z.Exact (x + y)) :
    ∃ h l : ℚ, value? z.hi = some h ∧ value? z.lo = some l ∧
      (h : ℝ) + (l : ℝ) = (x : ℝ) + (y : ℝ) := by
  obtain ⟨h, hh, _, hl⟩ := hz
  exact ⟨h, x + y - h, hh, hl, by push_cast; abel⟩

/-- The relative bound holds even for tiny sums of two grid values. -/
theorem Sum.Exact.tail_bound {z : Sum F} (hz : z.Exact (x + y))
    (ha : value? a = some x) (hb : value? b = some y) {l : ℚ} (hl : value? z.lo = some l) :
    |l| ≤ |x + y| * (2 : ℚ) ^ (-(F.fmt.prec : ℤ)) := by
  obtain ⟨_, _, hr, he⟩ := hz
  rw [Option.some.inj (hl.symm.trans he)]
  exact Proofs.Numeric.EFT.Add.sum_error (value_spec ha).1 (value_spec hb).1 hr

end Silmaril.Numeric.EFT.Add
