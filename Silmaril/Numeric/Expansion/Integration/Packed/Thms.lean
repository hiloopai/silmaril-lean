module

public import Silmaril.Numeric.Expansion.Integration.Packed.Defs
public import Silmaril.Numeric.Expansion.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Separation
import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Fused

/-! Binary64 expansion laws on accepted operations. No local separation premise. -/

public section

namespace Silmaril.Numeric.Expansion.Integration.Packed

open Ieee754

variable {x y : Binary64} {p : Pair Binary64} {e : ℤ}

theorem value_finite (h : Finite x) : EFT.Add.value? x = some (ops.val x) :=
  Proofs.Numeric.Expansion.Integration.Packed.value_finite h

theorem val_zero : ops.val ops.zero = 0 :=
  by simpa only [ops] using Proofs.Numeric.Expansion.Integration.Packed.val_zero

theorem isZero_iff (h : Finite x) : IsZero x ↔ ops.val x = 0 :=
  Proofs.Numeric.Expansion.Integration.Packed.isZero_iff h

theorem finite_neg (x : Binary64) : Finite (-x) ↔ Finite x :=
  Proofs.Numeric.Expansion.Integration.Packed.finite_neg x

theorem val_neg (x : Binary64) : ops.val (-x) = -ops.val x :=
  Proofs.Numeric.Expansion.Integration.Packed.val_neg x

theorem sum_accept_iff :
    (ops.twoSum x y).isSome ↔ Finite x ∧ Finite y ∧ Finite (x + y) ∧ Finite (x + y - x) := by
  simp only [ops, twoSum?]
  split_ifs <;> simp_all

theorem product_accept_iff :
    (ops.twoProduct x y).isSome ↔ Finite x ∧ Finite y ∧ (IsZero x ∨ IsZero y ∨ ProductRange x y) := by
  simp only [ops, twoProduct?]
  split_ifs <;> simp_all
  tauto

theorem sum_spec (h : ops.twoSum x y = some p) :
    Finite x ∧ Finite y ∧ (EFT.Add.Sum.mk p.hi p.lo).Exact (ops.val x + ops.val y) :=
  Proofs.Numeric.Expansion.Integration.Packed.sum_spec h

theorem product_spec (h : ops.twoProduct x y = some p) :
    Finite x ∧ Finite y ∧ Finite p.hi ∧ Finite p.lo ∧
      ops.val p.hi + ops.val p.lo = ops.val x * ops.val y :=
  Proofs.Numeric.Expansion.Integration.Packed.product_spec h

theorem sumExact : SumExact ops :=
  Proofs.Numeric.Expansion.Integration.Packed.sumExact

theorem productExact : ProductExact ops := fun _ _ _ h => (product_spec h).2.2.2.2

theorem fits : Fits ops bands :=
  Proofs.Numeric.Expansion.Integration.Packed.fits

theorem multiple_iff (hx : ops.val x ≠ 0) :
    EFT.Product.Multiple e (ops.val x) ↔ e ≤ bands.low x :=
  Proofs.Numeric.Expansion.Integration.Packed.multiple_iff hx

theorem high_le_iff (hx : ops.val x ≠ 0) : bands.high x ≤ e ↔ |ops.val x| < 2 ^ e :=
  Proofs.Numeric.Expansion.Integration.Packed.high_le_iff hx

theorem rounded_multiple {f : Std.BinFormat} {t r : ℚ}
    (hr : EFT.Add.Rounded f t r) (ht : EFT.Product.Multiple e t) : EFT.Product.Multiple e r :=
  Proofs.Numeric.Expansion.Integration.Packed.rounded_multiple hr ht

theorem tail_le_inputs (h : ops.twoSum x y = some p) :
    |ops.val p.lo| ≤ |ops.val x| ∧ |ops.val p.lo| ≤ |ops.val y| :=
  Proofs.Numeric.Expansion.Integration.Packed.tail_le_inputs h

theorem sumSeparated : SumSeparated ops bands :=
  Proofs.Numeric.Expansion.Integration.Packed.sumSeparated

theorem sumBound : SumBound ops (2 ^ (-53 : ℤ)) 0 :=
  Proofs.Numeric.Expansion.Integration.Packed.sumBound

/-! ## List operations -/

variable {xs ys zs : List Binary64}

theorem normal_finite (hn : Normal ops bands xs) (hx : x ∈ xs) : Finite x :=
  Proofs.Numeric.Expansion.Integration.Packed.finite_of_nonzero (hn.1 x hx)

theorem grow_spec (hn : Normal ops bands xs) (h : grow? ops xs x = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs + ops.val x :=
  ⟨grow_normal sumSeparated hn h, grow_value sumExact h⟩

theorem sum_list_spec (hn : Normal ops bands xs) (h : sum? ops xs ys = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs + value ops ys :=
  ⟨sum_normal sumSeparated hn h, sum_value sumExact h⟩

theorem normalize_spec (h : normalize? xs = some zs) :
    (∀ x ∈ xs, Finite x) ∧ Normal ops bands zs ∧ value ops zs = value ops xs := by
  unfold normalize? at h
  split at h <;> try contradiction
  exact ⟨by assumption, by simpa [value] using sum_list_spec (normal_nil ops bands) h⟩

theorem scale_spec (h : scale? ops xs x = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs * ops.val x :=
  ⟨scale_normal sumSeparated h, scale_value sumExact productExact h⟩

theorem product_list_spec (h : product? ops xs ys = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs * value ops ys :=
  ⟨product_normal sumSeparated h, product_value sumExact productExact h⟩

theorem compress_spec (h : compress? ops xs = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs :=
  ⟨compress_normal sumSeparated h, compress_value sumExact h⟩

theorem leading_sign (hn : Normal ops bands xs) :
    (value ops xs < 0 ↔ ops.val (leading ops xs) < 0) ∧
    (0 < value ops xs ↔ 0 < ops.val (leading ops xs)) ∧
    (value ops xs = 0 ↔ xs = []) :=
  Expansion.leading_sign fits val_zero hn

theorem sign_eq (hn : Normal ops bands xs) :
    sign xs = if value ops xs < 0 then .lt else if 0 < value ops xs then .gt else .eq :=
  Proofs.Numeric.Expansion.Integration.Packed.sign_eq hn

theorem estimate_error {q : Binary64} {r : ℚ} (h : estimate? ops xs = some (q, r)) :
    |value ops xs - ops.val q| ≤ r ∧
      r ≤ ((1 + 2 ^ (-53 : ℤ)) ^ (xs.length - 1) - 1) * mass ops xs :=
  ⟨Expansion.estimate_error sumExact val_zero h,
    by simpa only [add_zero] using estimate_bound sumExact (by positivity) sumBound h⟩

/-! ## Optional fused products -/

theorem product_multiple_iff (hx : ops.val x ≠ 0) (hy : ops.val y ≠ 0) :
    EFT.Product.Multiple e (ops.val x * ops.val y) ↔ e ≤ bands.low x + bands.low y :=
  Proofs.Numeric.Expansion.Integration.Packed.product_multiple_iff hx hy

/-- Agreement includes both rejection and the returned bits. -/
theorem fused_eq_checked (x y : Binary64) :
    fusedOps.twoProduct x y = (EFT.Product.Fused.checked? x y).map (fun z => ⟨z.hi, z.lo⟩) :=
  Proofs.Numeric.Expansion.Integration.Packed.fused_eq_checked x y

theorem fused_productExact : ProductExact fusedOps :=
  Proofs.Numeric.Expansion.Integration.Packed.fused_productExact

theorem fused_sumExact : SumExact fusedOps := sumExact

theorem fused_sumSeparated : SumSeparated fusedOps bands := sumSeparated

theorem fused_fits : Fits fusedOps bands := fits

theorem fused_value (xs : List Binary64) : value fusedOps xs = value ops xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [value, value, ih]; rfl

/-- Use the same normality, sign and value interface after a fused product. -/
theorem fused_product_list_spec (h : product? fusedOps xs ys = some zs) :
    Normal ops bands zs ∧ value ops zs = value ops xs * value ops ys :=
  ⟨product_normal (o := fusedOps) fused_sumSeparated h,
    by simpa only [fused_value] using product_value fused_sumExact fused_productExact h⟩

end Silmaril.Numeric.Expansion.Integration.Packed
