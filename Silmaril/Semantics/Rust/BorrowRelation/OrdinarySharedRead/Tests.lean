module

import Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Thms

/-!
# Positive and negative examples for `OrdinarySharedRead`

Kernel-checked examples exercising the canonical fragment and two single-model boundaries:

1. **Positive (three-model `agreement`):** boundary byte `255` (`0xFF`) read three times
   through two aliasing RustBelt handles (`0` and `2`, alongside an unrelated `.cell 0`
   slot), an actively protected top `.sharedRO` item in POPL20 (`calls := [4]`), and the
   canonical Tree Borrows child `treeTag = [1]`.
2. **Positive (POPL20-local):** `stackRead` succeeds and preserves the stack for the
   `.sharedRW` branch of `TopShared`.
3. **Negative (POPL20-local guard):** a `.disabled` top item (outside `TopShared`) fails
   `access1`, so `stackRead` returns `none` and withholds the external byte.
4. **Negative (RustBelt-local interface):** `Cell`'s `.get` on an ordinary slot (outside
   the `.read` fragment) returns `.error (.expectedCell 0)`.

Examples 3 and 4 are single-model guard/interface rejections, not cross-model separating
traces (contrast `BorrowRelation.sibling_retag_separates`).
-/

namespace Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead

open StackedBorrows

-- Handles 0 and 2 both refer to the ordinary word at location 1; handle 1 refers to `.cell 0`.
private def belt : RustBelt.State := ⟨[1, 0, 1], [.cell 0, .ordinary 255]⟩
private def stack : POPL20.Stack :=
  [⟨.sharedRO, .tagged 7, some 4⟩, ⟨.unique, .tagged 0, none⟩]

example : ∃ tree,
    (TreeBorrows.State.initial 255).step (.retag .root .shared) =
        .ok (tree, .retagged treeTag) ∧
      RustBelt.run belt [⟨0, .read⟩, ⟨2, .read⟩, ⟨0, .read⟩] =
        .ok (belt, [.value 255, .value 255, .value 255]) ∧
      stackReads 255 [4] 7 stack 3 = some (stack, [255, 255, 255]) ∧
      tree.run [.read treeTag, .read treeTag, .read treeTag] =
        .ok (tree, [.read 255, .read 255, .read 255]) := by
  obtain ⟨tree, setup⟩ := tree_shared_exists 255
  have related : Related belt 1 stack 7 255 tree :=
    ⟨rfl, ⟨.sharedRO, some 4, _, Or.inl rfl, rfl⟩, setup⟩
  have admitted : HandlesAt belt 1 [0, 2, 0] := by
    intro handle mem
    simp at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  exact ⟨tree, setup, agreement related [4] [0, 2, 0] admitted⟩

example : stackRead 255 [] 7 [⟨.sharedRW, .tagged 7, none⟩] =
    some ([⟨.sharedRW, .tagged 7, none⟩], 255) := rfl

-- The disabled item cannot grant a read. No memory observation is returned.
example : stackRead 255 [] 7 [⟨.disabled, .tagged 7, none⟩] = none := rfl

-- `get` expects a Cell, even when the ordinary slot is present and readable.
example : RustBelt.step belt ⟨0, .get⟩ = .error (.expectedCell 0) := rfl

end Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead
