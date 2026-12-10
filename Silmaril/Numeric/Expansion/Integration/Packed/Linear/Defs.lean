module

public import Silmaril.Numeric.Expansion.Integration.Packed.Defs
public import Silmaril.Numeric.Expansion.Linear.Defs

/-! Linear binary64 expansion sum, scale and compression. -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear

open Ieee754
open Expansion.Linear (Level)

/-- Callback for the linear algorithms. Requires large-first magnitude order.
Use `fast?` for a standalone call with untrusted operand order. -/
def fastCore? (x y : Binary64) : Option (Pair Binary64) :=
  if Finite x ∧ Finite y ∧ Finite (x + y) then
    let p := EFT.Add.fastTwoSum x y
    some ⟨p.hi, p.lo⟩
  else none

/-- Check magnitude order by the unsigned exponent and fraction fields. -/
def fast? (x y : Binary64) : Option (Pair Binary64) :=
  if y.magnitudeIndex ≤ x.magnitudeIndex then fastCore? x y else none

/-- Stable merge, one ordered fast sum, then unrestricted TwoSum.
Check strong nonoverlap on both inputs and the result. -/
def fastSum? (xs ys : List Binary64) : Option (List Binary64) :=
  Expansion.Linear.fastSum? ops fastCore? bands xs ys

/-- Check the requested shape before and after the linear Dekker scale.
Reject a nonfinite scalar even when the list is empty. -/
def scale? (k : Level) (xs : List Binary64) (a : Binary64) : Option (List Binary64) :=
  if Finite a then Expansion.Linear.scale? ops fastCore? bands k xs a else none

/-- The same schedule with one explicitly fused correction per product. -/
def scaleFused? (k : Level) (xs : List Binary64) (a : Binary64) : Option (List Binary64) :=
  if Finite a then Expansion.Linear.scale? fusedOps fastCore? bands k xs a else none

/-- Validate nonoverlap once. Operand order on both passes and nonadjacency
of the result follow from the input, so no further order or shape test runs. -/
def compress? (xs : List Binary64) : Option (List Binary64) :=
  if Expansion.Linear.valid ops bands .normal xs then
    match xs with
    | [] => some []
    | x :: rest => do
      let (q, hs) ← down? { ops with twoSum := fastCore? } x rest
      grow? { ops with twoSum := fun a y => fastCore? y a } hs q
  else none

/-- Disjointness with these endpoints requires a vacant bit between words. -/
def spaced : Bands Binary64 := { bands with high := fun x => bands.high x + 1 }

/-- Sufficient input spacing for nonadjacent scale. Allow one carry bit
above each exact product and leave a vacant bit before the next product. -/
def ScaleSpaced (xs : List Binary64) (a : Binary64) : Prop :=
  xs.Pairwise (fun x y => bands.high x + bands.high a + 1 < bands.low y + bands.low a)

instance (xs : List Binary64) (a : Binary64) : Decidable (ScaleSpaced xs a) := by
  unfold ScaleSpaced
  infer_instance

end Silmaril.Numeric.Expansion.Integration.Packed.Linear
