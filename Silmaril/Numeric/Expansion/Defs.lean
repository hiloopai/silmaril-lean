module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order

/-! # Finite expansions in increasing order of significance

The empty list denotes zero. Pair operations may reject inputs or intermediate
rounds. See `docs/projects/systems/compositional-isa/expansion.md` for variants.
-/

@[expose] public section

namespace Silmaril.Numeric.Expansion

structure Pair (α : Type) where
  hi : α
  lo : α
  deriving DecidableEq, Repr

/-- Each component denotes a finite value. Either encoding of zero may have value zero. -/
structure Ops (α : Type) where
  val : α → ℚ
  zero : α
  twoSum : α → α → Option (Pair α)
  twoProduct : α → α → Option (Pair α)

variable {α : Type} (o : Ops α)

def SumExact : Prop :=
  ∀ x y p, o.twoSum x y = some p → o.val p.hi + o.val p.lo = o.val x + o.val y

def ProductExact : Prop :=
  ∀ x y p, o.twoProduct x y = some p → o.val p.hi + o.val p.lo = o.val x * o.val y

def value : List α → ℚ
  | [] => 0
  | x :: xs => o.val x + value xs

def leading (xs : List α) : α := xs.getLastD o.zero

/-- Insert a word only when its exact value is nonzero. -/
def emit (x : α) (xs : List α) : List α :=
  if o.val x = 0 then xs else x :: xs

/-- GROW-EXPANSION with zero elimination. The incoming scalar can have any magnitude. -/
def grow? : List α → α → Option (List α)
  | [], a => some (emit o a [])
  | x :: xs, a => do
    let p ← o.twoSum a x
    return emit o p.lo (← grow? xs p.hi)

/-- Add every word of the right argument to the entire running expansion. -/
def sum? (xs : List α) : List α → Option (List α)
  | [] => some xs
  | y :: ys => do sum? (← grow? o xs y) ys

/-- Low then high from each product, before renormalization. -/
def components? (a : α) : List α → Option (List α)
  | [] => some []
  | x :: xs => do
    let p ← o.twoProduct x a
    return p.lo :: p.hi :: (← components? a xs)

def scale? (xs : List α) (a : α) : Option (List α) := do
  sum? o [] (← components? o a xs)

/-- Distribute over the right expansion and sum the scaled rows. -/
def product? (xs : List α) : List α → Option (List α)
  | [] => some []
  | y :: ys => do
    let row ← scale? o xs y
    sum? o (← product? xs ys) row

/-- Descending compression. Keep a high word only when the residual is nonzero. -/
def down? (x : α) : List α → Option (α × List α)
  | [] => some (x, [])
  | y :: ys => do
    let (q, hs) ← down? y ys
    let p ← o.twoSum q x
    return if o.val p.lo = 0 then (p.hi, hs) else (p.lo, p.hi :: hs)

/-- Two passes, with full repeated grow on the way up. -/
def compress? : List α → Option (List α)
  | [] => some []
  | x :: xs => do
    let (q, hs) ← down? o x xs
    sum? o (emit o q []) hs

/-- Accumulate the high words and bound the discarded residuals in exact arithmetic. -/
def estimateFrom? (a : α) : List α → Option (α × ℚ)
  | [] => some (a, 0)
  | x :: xs => do
    let p ← o.twoSum a x
    let (q, r) ← estimateFrom? p.hi xs
    return (q, |o.val p.lo| + r)

def estimate? : List α → Option (α × ℚ)
  | [] => some (o.zero, 0)
  | x :: xs => estimateFrom? o x xs

/-- Sum of magnitudes, allowing cancellation in the expansion. -/
def mass : List α → ℚ
  | [] => 0
  | x :: xs => |o.val x| + mass xs

/-- Per-addition error with unit roundoff `u` and absolute allowance `u * tiny`. -/
def SumBound (u tiny : ℚ) : Prop :=
  ∀ x y p, o.twoSum x y = some p → |o.val p.lo| ≤ u * (|o.val x + o.val y| + tiny)

/-- A half-open interval of binary bit positions for each nonzero word. -/
structure Bands (α : Type) where
  low : α → ℤ
  high : α → ℤ

variable (b : Bands α)

/-- Integral multiple of the lower quantum, with room for that quantum below
the exclusive upper endpoint. Endpoints may enclose unused bits. -/
def FitsAt (q : ℚ) (low high : ℤ) : Prop :=
  q ≠ 0 → (q / 2 ^ low).den = 1 ∧ 2 ^ low ≤ |q| ∧ |q| + 2 ^ low ≤ 2 ^ high

instance (q : ℚ) (low high : ℤ) : Decidable (FitsAt q low high) := by
  unfold FitsAt
  infer_instance

def Fits : Prop :=
  ∀ x, FitsAt (o.val x) (b.low x) (b.high x)

def Normal (xs : List α) : Prop :=
  (∀ x ∈ xs, o.val x ≠ 0) ∧ xs.Pairwise (fun x y => b.high x ≤ b.low y)

instance (xs : List α) : Decidable (Normal o b xs) := by
  unfold Normal
  infer_instance

/-- A nonzero result starts no lower than at least one nonzero input. -/
def Inherits (x y z : α) : Prop :=
  o.val z = 0 ∨ (o.val x ≠ 0 ∧ b.low x ≤ b.low z) ∨ (o.val y ≠ 0 ∧ b.low y ≤ b.low z)

/-- Local requirements on a sum, independent of its value equation.
The residual fits below the high word and ends no higher than the right input. -/
def Separated (x y : α) (p : Pair α) : Prop :=
  Inherits o b x y p.hi ∧ Inherits o b x y p.lo ∧
    (o.val p.lo ≠ 0 → o.val p.hi ≠ 0 ∧ b.high p.lo ≤ b.low p.hi ∧ b.high p.lo ≤ b.high y)

instance (x y : α) (p : Pair α) : Decidable (Separated o b x y p) := by
  unfold Separated Inherits
  infer_instance

def SumSeparated : Prop :=
  ∀ x y p, o.twoSum x y = some p → Separated o b x y p

/-- Reference adapter for candidate transforms. Check the exact identities
and local sum separation, preserving rejection by the underlying operations. -/
def checked : Ops α where
  val := o.val
  zero := o.zero
  twoSum x y := (o.twoSum x y).filter fun p =>
    decide (o.val p.hi + o.val p.lo = o.val x + o.val y ∧ Separated o b x y p)
  twoProduct x y := (o.twoProduct x y).filter fun p =>
    decide (o.val p.hi + o.val p.lo = o.val x * o.val y)

end Silmaril.Numeric.Expansion
