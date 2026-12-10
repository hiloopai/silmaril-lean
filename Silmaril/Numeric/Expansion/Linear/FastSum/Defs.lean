module

public import Silmaril.Numeric.Expansion.Linear.Defs

/-! # Input bounds and local rounding laws for FAST-EXPANSION-SUM -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Linear.FastSum

variable {α : Type} (o : Ops α) (b : Bands α)

/-- An input-only bound. Before reading a word, the total magnitude already
read is at most its low quantum times `2^w`. Start with `m = 0`. -/
def Budget (w : ℤ) (m : ℚ) : List α → Prop
  | [] => True
  | x :: xs => m ≤ 2 ^ (b.low x + w) ∧ Budget w (m + |o.val x|) xs

instance budgetDecidable (w : ℤ) (m : ℚ) : (xs : List α) → Decidable (Budget o b w m xs)
  | [] => isTrue trivial
  | x :: xs =>
    letI := budgetDecidable w (m + |o.val x|) xs
    inferInstanceAs (Decidable (m ≤ 2 ^ (b.low x + w) ∧ Budget o b w (m + |o.val x|) xs))

/-- Occupied bit span, independent of the exponent range. -/
def Width (w : ℤ) (xs : List α) : Prop := ∀ x ∈ xs, b.high x ≤ b.low x + w

instance (w : ℤ) (xs : List α) : Decidable (Width b w xs) := by
  unfold Width
  infer_instance

/-- A residual reaching bit `e` needs an exact sum at least `2^(e+p)`
plus the residual magnitude. The inequality allows a nearest-even midpoint. -/
def Threshold (p : ℤ) (t : ℚ) (l : α) : Prop :=
  o.val l ≠ 0 → 2 ^ (b.high l - 1 + p) + |o.val l| ≤ |t|

/-- Single-pair laws. `d = 0` allows touching, `d = 1` requires a gap. -/
structure Step (p d : ℤ) (x y : α) (r : Pair α) : Prop where
  exactSum : o.val r.hi + o.val r.lo = o.val x + o.val y
  high : Inherits o b x y r.hi
  low : Inherits o b x y r.lo
  gap : o.val r.lo ≠ 0 → b.high r.lo + d ≤ b.low r.hi
  threshold : Threshold o b p (o.val x + o.val y) r.lo

structure Laws (f : Fast α) (p d : ℤ) : Prop where
  sum : ∀ x y r, o.twoSum x y = some r → Step o b p d x y r
  fast : ∀ x y r, |o.val y| ≤ |o.val x| → f x y = some r → Step o b p d x y r

end Silmaril.Numeric.Expansion.Linear.FastSum
