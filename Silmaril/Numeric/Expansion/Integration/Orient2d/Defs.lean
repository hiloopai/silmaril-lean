module

public import Silmaril.Numeric.Expansion.Defs
public import Silmaril.Numeric.Expansion.Predicate.Defs

/-! # Adaptive determinant expansions following Shewchuk's orient2d

The partial refinement follows the rounded filter and precedes the integer-grid fallback.
See `docs/projects/systems/compositional-isa/expansion-orient2d.md` for the stopping rule.
-/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754

/-- Coordinate conversion and error-free transforms may decline exceptional ranges. -/
structure Backend (F : Std.Interchange) (α : Type) where
  ops : Ops α
  bands : Bands α
  neg : α → α
  read? : Binary F → Option α

variable {F : Std.Interchange} {α : Type} (k : Backend F α)

structure Laws : Prop where
  read : ∀ x y, Filter.Finite x → k.read? x = some y → k.ops.val y = Filter.value x
  neg : ∀ x, k.ops.val (k.neg x) = -k.ops.val x
  zero : k.ops.val k.ops.zero = 0
  sum : SumExact k.ops
  product : ProductExact k.ops
  separated : SumSeparated k.ops k.bands
  fits : Fits k.ops k.bands

structure Differences (α : Type) where
  ax : Pair α
  ay : Pair α
  bx : Pair α
  by' : Pair α
  deriving DecidableEq, Repr

/-- Translate by c. Negation is exact, so TwoSum recovers each subtraction tail. -/
def differences? (a b c : Predicate.Point F) : Option (Differences α) := do
  let nx := k.neg (← k.read? c.x)
  let ny := k.neg (← k.read? c.y)
  let ax ← k.ops.twoSum (← k.read? a.x) nx
  let ay ← k.ops.twoSum (← k.read? a.y) ny
  let bx ← k.ops.twoSum (← k.read? b.x) nx
  let by' ← k.ops.twoSum (← k.read? b.y) ny
  return ⟨ax, ay, bx, by'⟩

abbrev Terms (α : Type) := List (α × α)

def heads (d : Differences α) : Terms α :=
  [(d.ax.hi, d.by'.hi), (k.neg d.ay.hi, d.bx.hi)]

def cross (d : Differences α) : Terms α :=
  [(d.ax.lo, d.by'.hi), (k.neg d.ay.lo, d.bx.hi),
   (d.ax.hi, d.by'.lo), (k.neg d.ay.hi, d.bx.lo)]

def tails (d : Differences α) : Terms α :=
  [(d.ax.lo, d.by'.lo), (k.neg d.ay.lo, d.bx.lo)]

/-- Specification only. -/
def total (o : Ops α) : Terms α → ℚ
  | [] => 0
  | (x, y) :: ts => o.val x * o.val y + total o ts

/-- Grow the expansion by the low and high words of each signed product. -/
def accumulate? (o : Ops α) (xs : List α) : Terms α → Option (List α)
  | [] => some xs
  | (x, y) :: ts => do
    if o.val x = 0 ∨ o.val y = 0 then accumulate? o xs ts
    else
      let p ← o.twoProduct x y
      let ys ← sum? o xs (emit o p.lo (emit o p.hi []))
      accumulate? o ys ts

/-- Each omitted product is zero or smaller than one eighth of the first quantum.
With an empty expansion only zero products are safe to omit. -/
def Small (xs : List α) (t : α × α) : Prop :=
  k.ops.val t.1 = 0 ∨ k.ops.val t.2 = 0 ∨
    match xs with
    | [] => False
    | a :: _ => k.bands.high t.1 + k.bands.high t.2 ≤ k.bands.low a - 3

instance (xs : List α) (t : α × α) : Decidable (Small k xs t) := by
  cases xs <;> unfold Small <;> infer_instance

def Safe (xs : List α) (ts : Terms α) : Prop := ∀ t ∈ ts, Small k xs t

instance (xs : List α) (ts : Terms α) : Decidable (Safe k xs ts) := by
  unfold Safe
  infer_instance

inductive Stage where
  | heads
  | linear
  | full
  deriving DecidableEq, Repr

def Stage.limit : Stage → ℕ
  | .heads => 4
  | .linear => 12
  | .full => 16

def remaining (d : Differences α) : Stage → Terms α
  | .heads => cross k d ++ tails k d
  | .linear => tails k d
  | .full => []

structure Result (α : Type) where
  stage : Stage
  words : List α
  deriving DecidableEq, Repr

def stages? (d : Differences α) : Option (Result α) := do
  let h ← accumulate? k.ops [] (heads k d)
  if Safe k h (remaining k d .heads) then return ⟨.heads, h⟩
  let l ← accumulate? k.ops h (cross k d)
  if Safe k l (remaining k d .linear) then return ⟨.linear, l⟩
  let f ← accumulate? k.ops l (tails k d)
  return ⟨.full, f⟩

/-- Successful transforms and precise guard outcomes on a refinement path. -/
def Reached (d : Differences α) (r : Result α) : Prop :=
  ∃ h, accumulate? k.ops [] (heads k d) = some h ∧
    ((Safe k h (remaining k d .heads) ∧ r = ⟨.heads, h⟩) ∨
     (¬ Safe k h (remaining k d .heads) ∧
       ∃ l, accumulate? k.ops h (cross k d) = some l ∧
         ((Safe k l (remaining k d .linear) ∧ r = ⟨.linear, l⟩) ∨
          (¬ Safe k l (remaining k d .linear) ∧
           accumulate? k.ops l (tails k d) = some r.words ∧ r.stage = .full))))

def expand? (a b c : Predicate.Point F) : Option (Result α) := do
  stages? k (← differences? k a b c)

def sign (q : ℚ) : Ordering := if q < 0 then .lt else if 0 < q then .gt else .eq

def refine : Predicate.Refinement F := fun a b c =>
  (expand? k a b c).map fun r => sign (k.ops.val (leading k.ops r.words))

def orient2d (a b c : Predicate.Point F) : Option Predicate.Answer :=
  Predicate.orient2dWith (refine k) a b c

end Silmaril.Numeric.Expansion.Orient2d
