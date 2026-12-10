module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs

/-! Compose the binary64 linear passes. Validate external lists once.
Arithmetic entry points assume the invariant and do not rescan their operands. -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose

open Ieee754

abbrev Nonadjacent (xs : List Binary64) : Prop :=
  Expansion.Linear.Shape ops bands .nonadjacent xs

/-- Accept an external list unchanged if it has the reusable shape.
For normal inputs that touch, use `Packed.Linear.compress?` instead. -/
def input? (xs : List Binary64) : Option (List Binary64) :=
  if Expansion.Linear.valid ops bands .nonadjacent xs then some xs else none

/-- Requires strong inputs. Even a nonadjacent pair of inputs can give
a merely normal intermediate. Compress it before any further fast sum. -/
def sum? (xs ys : List Binary64) : Option (List Binary64) := do
  let ws ← Expansion.Linear.fastSumRaw? ops fastCore? xs ys
  Expansion.Linear.compressRaw? ops fastCore? ws

/-- Requires nonadjacent input. Choose `ops` or `fusedOps`.
Check the scalar even if the list is empty. -/
def scale? (o : Ops Binary64) (xs : List Binary64) (a : Binary64) : Option (List Binary64) :=
  if Finite a then Expansion.Linear.scaleRaw? o fastCore? xs a else none

/-- Scale by each right-hand word and combine the rows from last to first.
Only the left list must be nonadjacent. Skip repair when the suffix sums to zero. -/
def product? (o : Ops Binary64) (xs : List Binary64) : List Binary64 → Option (List Binary64)
  | [] => some []
  | y :: ys => do
    let row ← scale? o xs y
    let rest ← product? o xs ys
    if rest.isEmpty then some row else sum? row rest

end Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose
