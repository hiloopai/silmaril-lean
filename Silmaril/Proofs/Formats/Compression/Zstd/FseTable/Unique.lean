module

public import Silmaril.Formats.Compression.Zstd.FseTable.Defs
import Init.Omega

public section

/-! An FSE distribution determines its decoding table. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Unique

open Silmaril.Formats.Compression.Zstd.FseTable

/-- Two orderings of the same placements, both listed by consecutive states,
are equal: the state at index `i` is `i`, and only one placement has it. -/
theorem ordered_unique {pairs ordered ordered' : List (Nat × Nat)} {size : Nat}
    (perm : ordered.Perm pairs) (perm' : ordered'.Perm pairs)
    (keys : ordered.map Prod.fst = List.range size)
    (keys' : ordered'.map Prod.fst = List.range size) : ordered = ordered' := by
  have lengths : ordered.length = ordered'.length := by
    have := congrArg List.length keys; have := congrArg List.length keys'
    simp only [List.length_map, List.length_range] at *; omega
  apply List.ext_getElem lengths
  intro i h h'
  have key : ordered[i].1 = i := by
    have := congrArg (fun l => l[i]?) keys
    simp only [List.getElem?_map, List.getElem?_range (show i < size by
      have := congrArg List.length keys; simp at this; omega), List.getElem?_eq_getElem h,
      Option.map_some, Option.some.injEq] at this
    exact this
  have key' : ordered'[i].1 = i := by
    have := congrArg (fun l => l[i]?) keys'
    simp only [List.getElem?_map, List.getElem?_range (show i < size by
      have := congrArg List.length keys'; simp at this; omega), List.getElem?_eq_getElem h',
      Option.map_some, Option.some.injEq] at this
    exact this
  -- `ordered[i]` is a placement, so it occurs in `ordered'`, whose only element
  -- with first component `i` is at index `i`.
  have member : ordered[i] ∈ ordered' := perm'.symm.subset (perm.subset (List.getElem_mem h))
  obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem member
  have keyJ : ordered'[j].1 = j := by
    have := congrArg (fun l => l[j]?) keys'
    simp only [List.getElem?_map, List.getElem?_range (show j < size by
      have := congrArg List.length keys'; simp at this; omega), List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at this
    exact this
  have : j = i := by rw [← keyJ, hEq, key]
  subst this
  exact hEq.symm

/-- The distribution determines the decoding table. -/
theorem tableWire_unique {dist : Distribution} {table table' : Table} (wire : TableWire dist table)
    (wire' : TableWire dist table') : table = table' := by
  obtain ⟨symbols, ⟨ordered, perm, keys, rfl⟩, log, rows⟩ := wire
  obtain ⟨symbols', ⟨ordered', perm', keys', rfl⟩, log', rows'⟩ := wire'
  have := ordered_unique perm perm' keys keys'
  subst this
  cases table; cases table'
  simp only at log log' rows rows'
  rw [log, log', rows, rows']

end Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Unique
