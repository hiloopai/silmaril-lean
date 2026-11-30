module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse

private def root : Item :=
  ⟨⟨7, [], none, .disabled⟩,
    fun off => if off = -1 ∨ off = 0 then some ⟨.initialized, .active⟩ else none⟩

private def child : Item := ⟨⟨42, [7], none, .frozen⟩, fun _ => none⟩

private def state : State where
  heap := fun loc =>
    if loc = (1, -1) then some (.pointer (2, 3) 99)
    else if loc = (1, 0) then some .poison else none
  blocks := fun b => if b = 1 then some [root, child] else none
  calls := [0]
  nextTag := 100
  nextCall := 1

private def range : Place := ⟨(1, -1), 7, 2⟩

-- Copies return a dangling pointer and stored poison in address order. The
-- unchanged foreign permission is materialized even though it equals the default.
#guard
  match state.copy range with
  | some (v, s) =>
    v == [.pointer (2, 3) 99, .poison] &&
      (s.blocks 1).map (List.map fun item => item.entries (-1)) ==
        some [some ⟨.initialized, .active⟩, some ⟨.lazy, .frozen⟩] &&
      (s.blocks 1).map (List.map fun item => item.entries 1) == some [none, none]
  | none => false

-- A zero-size read does not look up its block, tag or cells.
#guard ((state.copy ⟨(8, -1), 99, 0⟩).map Prod.fst) == some []

-- Missing cell, missing tag, and missing borrow block with a present cell.
#guard (state.copy { range with size := 3 }).isNone
#guard (state.copy { range with tag := 99 }).isNone
#guard (({ state with blocks := fun _ => none } : State).copy range).isNone

-- An active protector rejects a foreign read at a present initialized cell.
private def protectedChild : Item :=
  ⟨⟨42, [7], some ⟨0, .weak⟩, .reserved false⟩,
    fun off => if off = 0 then some ⟨.initialized, .active⟩ else none⟩

#guard (({ state with blocks := fun b => if b = 1 then some [root, protectedChild] else none } :
  State).copy range).isNone

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse
