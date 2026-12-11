module

public import Silmaril.Numeric.Superaccumulator.Binned.Delivery.Defs
public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
public import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Rounding.Defs

/-! Exact block reductions with interchangeable kernels and integer-only final rounding. -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Algorithms

open Ieee754 Ieee754.Std

/-- A kernel at a particular format and grid. Specialized binary64 kernels only sum. -/
inductive Backend : Interchange → Kind → Type
  | dense {F k} : Backend F k
  | binned {F k} : Backend F k
  | chunked {F k} (w n : Nat) : Backend F k
  | buffered : Backend .binary64 .sum
  | overlap : Backend .binary64 .sum
  | twoLevel : Backend .binary64 .sum

variable {F : Interchange} {k : Kind}

/-- Admission depends only on block length, including zeros and special inputs. -/
def Backend.accepts (b : Backend F k) (m : Nat) : Bool :=
  match b with
  | .dense | .binned | .buffered => true
  | .chunked w n => decide (width F k m ≤ w * (n + 1))
  | .overlap | .twoLevel => decide (m ≤ Overlap.capacity)

/-- Execute the selected kernel and export its unrounded grid total, count and summary. -/
def Backend.run? (b : Backend F k) (xs : List (Binned.Input F k)) : Option (State F k) :=
  match b with
  | .dense => some (reduce (Binned.denseInput F k) xs)
  | .binned => some (Binned.accumulate F k xs).toDense
  | .chunked w n =>
    if (Backend.chunked w n : Backend F k).accepts xs.length then
      (Chunked.Packed.block? w n (Binned.denseInput F k) xs).map Chunked.Packed.Acc.observe
    else none
  | .buffered => some (Buffered.collect xs).drain
  | .overlap => (Overlap.Packed.sum? xs).map Overlap.Packed.Acc.read
  | .twoLevel => (Buffered.Overlap.sum? xs).map Overlap.Packed.Acc.read

/-- A block can run alone or be joined with blocks using different kernels. -/
inductive Plan (F : Interchange) (k : Kind)
  | block (backend : Backend F k) (xs : List (Binned.Input F k))
  | join (left right : Plan F k)

/-- Specification order. Execution never flattens the plan. -/
def Plan.inputs : Plan F k → List (Binned.Input F k)
  | .block _ xs => xs
  | .join l r => l.inputs ++ r.inputs

def Plan.accepts : Plan F k → Bool
  | .block b xs => b.accepts xs.length
  | .join l r => l.accepts && r.accepts

/-- Heterogeneous joins use exact integer addition and the shared summary merge. -/
def Plan.run? : Plan F k → Option (State F k)
  | .block b xs => b.run? xs
  | .join l r => do
    let a ← l.run?
    let b ← r.run?
    return a.merge b

/-- Round once at the root without converting the signed grid total to a rational. -/
def Plan.finish? (t : Plan F k) (mode : RoundingMode) : Option (Result (Binary F)) :=
  t.run?.map (fun a => Superaccumulator.Rounding.finish a mode)

end Silmaril.Numeric.Superaccumulator.Algorithms
