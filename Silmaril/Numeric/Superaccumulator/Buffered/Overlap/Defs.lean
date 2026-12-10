module

public import Silmaril.Numeric.Superaccumulator.Buffered.Defs
public import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Defs

/-! # Two-level binary64 sums with local transfers into overlapping chunks -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Buffered.Overlap

open Ieee754
open Silmaril.Numeric.Superaccumulator.Overlap

/-- One traversal updates three adjacent chunks. The caller supplies a valid index. -/
def deposit3 : List ℤ → ℕ → ℤ → ℤ → ℤ → List ℤ
  | a :: b :: c :: cs, 0, l, m, h => (a + l) :: (b + m) :: (c + h) :: cs
  | a :: cs, j + 1, l, m, h => a :: deposit3 cs j l m h
  | cs, _, _, _, _ => cs

/-- One nonempty batch consumes one carry-budget slot and accounts for
`b.used` original inputs. Only the local split (at most 96 bits) is formed. -/
def transfer (s : Block) (i : ℕ) (b : Batch) : Block :=
  let a := prepare s
  let t := b.limbs i (keyShift i % 32)
  let sign := Superaccumulator.Overlap.signed (negative i)
  ⟨deposit3 a.chunks (keyShift i / 32) (sign t.lo) (sign t.mid) (sign t.hi),
   s.count + b.used, a.pending + 1⟩

structure Buffer where
  bins : Bins := ∅
  small : Block := empty
  count : ℕ := 0
  summary : Summary := {}

/-- Early transfer. An absent key consumes no budget. -/
def Buffer.flush (a : Buffer) (i : ℕ) : Buffer :=
  match a.bins[i]? with
  | none => a
  | some b => { a with bins := a.bins.erase i, small := transfer a.small i b }

/-- Raw step for a valid buffer with spare input capacity. -/
def Buffer.add (a : Buffer) (x : Binary64) : Buffer :=
  let i := key x
  if exponent i = 2047 then
    { a with small := { a.small with count := a.small.count + 1 }
             count := a.count + 1, summary := a.summary.merge (scalarSummary x) }
  else
    let b := a.bins[i]?.getD {}
    let full := b.used = limit
    { bins := a.bins.insert i ((if full then {} else b).push x)
      small := if full then transfer a.small i b else a.small
      count := a.count + 1
      summary := a.summary.merge (.finite (negative i)) }

/-- Guard total capacity once for an entire stream segment. -/
def Buffer.extend? (a : Buffer) (xs : List Binary64) : Option Buffer :=
  if a.count + xs.length ≤ capacity then some (xs.foldl Buffer.add a) else none

/-- Transfer live bins straight to the small accumulator. No input replay. -/
def Buffer.settle (a : Buffer) : Packed.Acc :=
  ⟨a.bins.foldl transfer a.small, a.summary⟩

def sum? (xs : List Binary64) : Option Packed.Acc :=
  (({} : Buffer).extend? xs).map Buffer.settle

/-- Use the existing small accumulator's chunkwise join for arbitrary partitions. -/
def run? : Packed.Tree → Option Packed.Acc
  | .batch xs => sum? xs
  | .join l r => do
    let a ← run? l
    let b ← run? r
    a.join? b

/-- Only final delivery reads the chunks as a dense integer. -/
def sumWith? (mode : RoundingMode) (xs : List Binary64) : Option (Result Binary64) :=
  (sum? xs).map fun a => a.read.finish mode

/-! The following observations are used only in the specification. -/

def held (bins : Bins) : ℕ := (bins.toList.map (fun p => p.2.used)).sum

def Buffer.project (a : Buffer) : Buffered.Acc :=
  ⟨a.bins, value a.small.chunks, a.count, a.summary⟩

structure Buffer.Valid (a : Buffer) : Prop where
  bins : a.project.Valid
  small : Superaccumulator.Overlap.Valid a.small
  balance : a.small.count + held a.bins = a.count
  total : a.count ≤ capacity

end Silmaril.Numeric.Superaccumulator.Buffered.Overlap
