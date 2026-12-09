module

/-! # Ordering FSE placements by state

`FseTable.Internal.assemble` orders its `(state, symbol)` placements by state.
`sortByState` is a structural, stable insertion sort; the kernel can evaluate
it. `Sort/Thms.lean` proves it equal to the `List.mergeSort` order and marks
that equality `@[csimp]`, so compiled code still runs `mergeSortByState`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Zstd.FseTable

/-- Insert before the first placement whose state is not smaller. -/
def insertByState (placement : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [placement]
  | next :: rest =>
    if placement.1 ≤ next.1 then placement :: next :: rest
    else next :: insertByState placement rest

def sortByState : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | placement :: rest => insertByState placement (sortByState rest)

/-- The merge-sort order used by compiled code. -/
def mergeSortByState (placements : List (Nat × Nat)) : List (Nat × Nat) :=
  placements.mergeSort fun left right => left.1 ≤ right.1

end Silmaril.Formats.Compression.Zstd.FseTable
