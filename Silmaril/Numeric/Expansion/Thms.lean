module

public import Silmaril.Numeric.Expansion.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Proofs.Numeric.Expansion.Arithmetic
import Silmaril.Proofs.Numeric.Expansion.Separation
import Silmaril.Proofs.Numeric.Expansion.Estimate

/-! # Contracts for finite expansions

Length bounds require no transform laws. Value laws require no ordering.
Propagation of bit separation uses only the local sum contract.
-/

public section

namespace Silmaril.Numeric.Expansion

variable {α : Type} {o : Ops α} {b : Bands α} {xs ys zs : List α} {a : α}

/-! ## Checked pair operations -/

theorem checked_sum_iff {x y : α} {p : Pair α} :
    (checked o b).twoSum x y = some p ↔ o.twoSum x y = some p ∧
      o.val p.hi + o.val p.lo = o.val x + o.val y ∧ Separated o b x y p := by
  simp only [checked, Option.filter_eq_some_iff, decide_eq_true_eq]

theorem checked_product_iff {x y : α} {p : Pair α} :
    (checked o b).twoProduct x y = some p ↔ o.twoProduct x y = some p ∧
      o.val p.hi + o.val p.lo = o.val x * o.val y := by
  simp only [checked, Option.filter_eq_some_iff, decide_eq_true_eq]

theorem checked_sumExact (o : Ops α) (b : Bands α) : SumExact (checked o b) :=
  fun _ _ _ h => (checked_sum_iff.mp h).2.1

theorem checked_productExact (o : Ops α) (b : Bands α) : ProductExact (checked o b) :=
  fun _ _ _ h => (checked_product_iff.mp h).2

theorem checked_sumSeparated (o : Ops α) (b : Bands α) : SumSeparated (checked o b) b :=
  fun _ _ _ h => (checked_sum_iff.mp h).2.2

/-! ## Expansion arithmetic -/

theorem normal_nil (o : Ops α) (b : Bands α) : Normal o b [] := by simp [Normal]

theorem fitsAt_scaled (n k : ℤ) (w : ℕ) (hn : |n| < 2 ^ w) :
    FitsAt ((n : ℚ) * 2 ^ k) k (k + w) :=
  Proofs.Numeric.Expansion.fitsAt_scaled n k w hn

theorem normal_cons :
    Normal o b (a :: xs) ↔
      o.val a ≠ 0 ∧ (∀ x ∈ xs, b.high a ≤ b.low x) ∧ Normal o b xs :=
  Proofs.Numeric.Expansion.normal_cons

theorem emit_normal (o : Ops α) (b : Bands α) (a : α) :
    Normal o b (emit o a []) :=
  Proofs.Numeric.Expansion.emit_normal o b a

theorem emit_value (o : Ops α) (x : α) (xs : List α) :
    value o (emit o x xs) = o.val x + value o xs :=
  Proofs.Numeric.Expansion.emit_value o x xs

theorem map_neg_value (neg : α → α) (hn : ∀ x, o.val (neg x) = -o.val x) (xs : List α) :
    value o (xs.map neg) = -value o xs :=
  Proofs.Numeric.Expansion.map_neg_value neg hn xs

theorem grow_value (s : SumExact o) (h : grow? o xs a = some zs) :
    value o zs = value o xs + o.val a :=
  Proofs.Numeric.Expansion.grow_value s h

theorem grow_length (h : grow? o xs a = some zs) : zs.length ≤ xs.length + 1 :=
  Proofs.Numeric.Expansion.grow_length h

theorem grow_normal (s : SumSeparated o b) (hn : Normal o b xs)
    (h : grow? o xs a = some zs) : Normal o b zs :=
  Proofs.Numeric.Expansion.grow_normal s hn h

theorem sum_value (s : SumExact o) (h : sum? o xs ys = some zs) :
    value o zs = value o xs + value o ys :=
  Proofs.Numeric.Expansion.sum_value s h

theorem sum_length (h : sum? o xs ys = some zs) : zs.length ≤ xs.length + ys.length :=
  Proofs.Numeric.Expansion.sum_length h

theorem sum_normal (s : SumSeparated o b) (hn : Normal o b xs)
    (h : sum? o xs ys = some zs) : Normal o b zs :=
  Proofs.Numeric.Expansion.sum_normal s hn h

theorem scale_value (s : SumExact o) (m : ProductExact o) (h : scale? o xs a = some zs) :
    value o zs = value o xs * o.val a :=
  Proofs.Numeric.Expansion.scale_value s m h

theorem scale_length (h : scale? o xs a = some zs) : zs.length ≤ 2 * xs.length :=
  Proofs.Numeric.Expansion.scale_length h

theorem scale_normal (s : SumSeparated o b) (h : scale? o xs a = some zs) :
    Normal o b zs :=
  Proofs.Numeric.Expansion.scale_normal s h

theorem product_value (s : SumExact o) (m : ProductExact o) (h : product? o xs ys = some zs) :
    value o zs = value o xs * value o ys :=
  Proofs.Numeric.Expansion.product_value s m h

theorem product_length (h : product? o xs ys = some zs) :
    zs.length ≤ 2 * xs.length * ys.length :=
  Proofs.Numeric.Expansion.product_length h

theorem product_normal (s : SumSeparated o b) (h : product? o xs ys = some zs) :
    Normal o b zs :=
  Proofs.Numeric.Expansion.product_normal s h

theorem compress_value (s : SumExact o) (h : compress? o xs = some zs) :
    value o zs = value o xs :=
  Proofs.Numeric.Expansion.compress_value s h

theorem compress_length (h : compress? o xs = some zs) : zs.length ≤ xs.length :=
  Proofs.Numeric.Expansion.compress_length h

theorem compress_normal (s : SumSeparated o b) (h : compress? o xs = some zs) :
    Normal o b zs :=
  Proofs.Numeric.Expansion.compress_normal s h

/-! ## Reading the leading word -/

theorem normal_order (f : Fits o b) (hn : Normal o b xs) :
    xs.Pairwise (fun x y => |o.val x| < |o.val y|) :=
  Proofs.Numeric.Expansion.normal_order f hn

/-- Strict error below the lowest occupied (or certified) bit of the last word. -/
theorem leading_error (f : Fits o b) (hn : Normal o b xs) (hne : xs ≠ []) :
    |value o xs - o.val (leading o xs)| < 2 ^ b.low (leading o xs) :=
  Proofs.Numeric.Expansion.leading_error f hn hne

/-- Both strict comparisons and exact cancellation, including the empty list. -/
theorem leading_sign (f : Fits o b) (z : o.val o.zero = 0) (hn : Normal o b xs) :
    (value o xs < 0 ↔ o.val (leading o xs) < 0) ∧
    (0 < value o xs ↔ 0 < o.val (leading o xs)) ∧
    (value o xs = 0 ↔ xs = []) :=
  Proofs.Numeric.Expansion.leading_sign f z hn

/-! ## Low-to-high estimate -/

variable {u tiny : ℚ}

theorem estimate_error (s : SumExact o) (z : o.val o.zero = 0) {q : α} {r : ℚ}
    (h : estimate? o xs = some (q, r)) : |value o xs - o.val q| ≤ r :=
  Proofs.Numeric.Expansion.estimate_error s z h

theorem estimate_sign (s : SumExact o) (z : o.val o.zero = 0) {q : α} {r : ℚ}
    (h : estimate? o xs = some (q, r)) :
    (r < o.val q → 0 < value o xs) ∧ (o.val q < -r → value o xs < 0) :=
  Proofs.Numeric.Expansion.estimate_sign s z h

theorem estimate_bound (s : SumExact o) (hu : 0 ≤ u) (e : SumBound o u tiny)
    {q : α} {r : ℚ} (h : estimate? o xs = some (q, r)) :
    r ≤ ((1 + u) ^ (xs.length - 1) - 1) * (mass o xs + tiny) :=
  Proofs.Numeric.Expansion.estimate_bound s hu e h

open Silmaril.Numeric.Ieee754 in
/-- The absolute allowance is half the least subnormal quantum. -/
theorem nearest_sumBound (s : SumExact o) (f : Std.BinFormat)
    (rn : ∀ x y p, o.twoSum x y = some p →
      let t := o.val x + o.val y
      o.val p.hi = Std.signed (decide (t < 0)) (Precision.nearest f (decide (t < 0)) |t|)) :
    SumBound o (2 ^ (-(f.prec : ℤ))) (2 ^ f.emin) :=
  Proofs.Numeric.Expansion.nearest_sumBound s f rn

end Silmaril.Numeric.Expansion
