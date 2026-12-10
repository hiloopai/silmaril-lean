module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs

/-! Local contracts for the binary64 linear scaling schedule. -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Linear.Scale

open Ieee754 Integration.Packed

/-- A rounded head and the exact residual, observed as signed rational values. -/
structure Settled (s : ℚ) (p : Pair Binary64) : Prop where
  rounded : EFT.Add.Rounded Std.Interchange.binary64.fmt s (val p.hi)
  tail : val p.lo = s - val p.hi

/-- Laws on successful pair operations. Neither law refers to a list or its shape. -/
structure Backend (o : Ops Binary64) : Prop where
  observe : o.val = val
  sum : ∀ x y p, o.twoSum x y = some p → Settled (val x + val y) p
  product : ∀ x y p, o.twoProduct x y = some p → Settled (val x * val y) p

/-- The fast addition need only work with the larger magnitude first. -/
def Ordered (f : Fast Binary64) : Prop :=
  ∀ x y p, |val y| ≤ |val x| → f x y = some p → Settled (val x + val y) p

/-- For every prefix reaching a fast addition, its operands are in order.
This includes executions that fail a later range guard. -/
def OrderedFrom (o : Ops Binary64) (f : Fast Binary64) (a q : Binary64) : List Binary64 → Prop
  | [] => True
  | x :: xs => ∀ p t, o.twoProduct x a = some p → o.twoSum q p.lo = some t →
      |o.val t.hi| ≤ |o.val p.hi| ∧
      ∀ u, f p.hi t.hi = some u → OrderedFrom o f a u.hi xs

def OrderedSteps (o : Ops Binary64) (f : Fast Binary64) (a : Binary64) : List Binary64 → Prop
  | [] => True
  | x :: xs => ∀ p, o.twoProduct x a = some p → OrderedFrom o f a p.hi xs

/-- Optional preprocessing for zero-padded inputs. Only the two zero encodings are removed. -/
def withoutZeros (xs : List Binary64) : List Binary64 :=
  xs.filter fun x => !decide (IsZero x)

/-- Continuation with no magnitude test. Use only through the validated entry point. -/
def passFrom? (o : Ops Binary64) (f : Fast Binary64) (a q : Binary64) :
    List Binary64 → Option (List Binary64)
  | [] => some (emit o q [])
  | x :: xs => do
    let p ← o.twoProduct x a
    let t ← o.twoSum q p.lo
    let u ← f p.hi t.hi
    return emit o t.lo (emit o u.lo (← passFrom? o f a u.hi xs))

/-- Validate the scalar and increasing nonoverlap once. No order or output
shape tests run. The pair operations retain their arithmetic range guards. -/
def run? (o : Ops Binary64) (f : Fast Binary64) (xs : List Binary64) (a : Binary64) :
    Option (List Binary64) :=
  if Finite a ∧ valid o bands .normal xs then
    match xs with
    | [] => some []
    | x :: rest => do
      let p ← o.twoProduct x a
      return emit o p.lo (← passFrom? o f a p.hi rest)
  else none

/-- Separately rounded products and three-operation FastTwoSum. -/
def dekker? (xs : List Binary64) (a : Binary64) : Option (List Binary64) :=
  run? ops Integration.Packed.Linear.fastCore? xs a

/-- Explicitly fused product corrections and the same ordered addition. -/
def fused? (xs : List Binary64) (a : Binary64) : Option (List Binary64) :=
  run? fusedOps Integration.Packed.Linear.fastCore? xs a

end Silmaril.Numeric.Expansion.Linear.Scale
