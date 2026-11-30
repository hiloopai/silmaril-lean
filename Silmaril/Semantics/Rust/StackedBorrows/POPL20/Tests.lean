module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms

/-!
# POPL 2020 one-location regressions

The examples named after the paper replay the borrow checks at the relevant location.
The public theorems in `Thms` quantify over all stacks and call lists.

Run with `lake build --wfail +Silmaril.Semantics.Rust.StackedBorrows.POPL20.Tests`.
-/

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def root : Item := ⟨.unique, .tagged 0, none⟩
private def raw : Item := ⟨.sharedRW, .untagged, none⟩
private def rw1 : Item := ⟨.sharedRW, .tagged 1, some 7⟩
private def rw2 : Item := ⟨.sharedRW, .tagged 2, none⟩
private def ro : Item := ⟨.sharedRO, .tagged 1, some 7⟩
private def disabled : Item := ⟨.disabled, .tagged 0, some 9⟩

-- The grantor can be below same-tag items that lack the requested permission.
example : access1 [disabled, ro, rw1, raw, root] .read (.tagged 1) [7, 9] =
    some (1, [disabled, ro, rw1, raw, root]) := rfl
example : access1 [disabled, ro, rw1, raw, root] .write (.tagged 1) [] =
    some (2, [rw1, raw, root]) := rfl
example : access1 [disabled, root] .read (.tagged 0) [9] =
    some (1, [disabled, root]) := rfl
example : access1 [root] .read .untagged [] = none := rfl
example : dealloc1 [] .untagged [] = none := rfl

-- Across an incompatible boundary even a SharedRW item is popped.
-- The protected SharedRW adjacent to the grantor survives and the index is the old one.
example : access1 [rw2, ro, rw1, raw, root] .write .untagged [] =
    some (3, [rw1, raw, root]) := rfl
example : access1 [rw2, ro, rw1, raw, root] .write .untagged [7] = none := rfl
example : access1 [rw2, rw1, raw, root] .write .untagged [7] =
    some (2, [rw2, rw1, raw, root]) := rfl

-- Write removal checks even Disabled items. Reads can pass an active Disabled item.
example : access1 [disabled, raw, root] .write .untagged [9] = none := rfl
example : access1 [disabled, raw, root] .read .untagged [9] =
    some (1, [disabled, raw, root]) := rfl

-- The grantor and items below it are checked on deallocation as well.
example : dealloc1 [rw1, raw, disabled, root] .untagged [7] = none := rfl
example : dealloc1 [rw1, raw, disabled, root] .untagged [9] = none := rfl
example : dealloc1 [rw1, raw, disabled, root] (.tagged 1) [7] = none := rfl
example : dealloc1 [rw1, raw, disabled, root] .untagged [8] = some () := rfl
example : dealloc1 [ro, root] (.tagged 1) [] = none := rfl

-- Example 1, §3.3. The second mutable reborrow pops the first through the common raw tag.
example : (do
    let stack ← reborrow1 [raw, root] .untagged (.tagged 2) (.uniqueRef false) true none []
    let stack ← reborrow1 stack .untagged (.tagged 3) (.uniqueRef false) true none []
    access1 stack .write (.tagged 2) []) = none := rfl
example : (do
    let stack ← reborrow1 [raw, root] .untagged (.tagged 2) (.uniqueRef false) true none []
    let stack ← reborrow1 stack .untagged (.tagged 3) (.uniqueRef false) true none []
    access1 stack .write (.tagged 3) []) =
    some (0, [⟨.unique, .tagged 3, none⟩, raw, root]) := rfl

-- Example 2, §3.6. The transmuted pointer still carries the tag of a frozen shared reference.
example : (do
    let (tag, stack, _) ← retag1 [ro, root] 3 [8] 8 (.tagged 1) .default (.ref false) true
    access1 stack .write tag [8]) = none := rfl
example : (do
    let (tag, stack, _) ← retag1 [ro, root] 3 [8] 8 (.tagged 1) .default (.ref false) true
    access1 stack .read tag [8]) =
    some (0, [⟨.sharedRO, .tagged 3, none⟩, ro, root]) := rfl

-- Example 2-down, §4.1. Function entry adds the protector that blocks the older raw write.
example : (do
    let (_, stack, _) ← retag1 [ro, raw, root] 3 [8] 8 (.tagged 1) .fnEntry (.ref false) true
    access1 stack .write .untagged [8]) = none := rfl
example : (do
    let (_, stack, _) ← retag1 [ro, raw, root] 3 [8] 8 (.tagged 1) .fnEntry (.ref false) true
    access1 stack .write .untagged []) = some (2, [raw, root]) := rfl

-- Example 3-down, §4.2. An older-pointer read or write hits the protected Unique.
private def protectedMut : Item := ⟨.unique, .tagged 3, some 8⟩
example : retag1 [raw, root] 3 [8] 8 .untagged .fnEntry (.ref true) true =
    some (.tagged 3, [protectedMut, raw, root], 4) := rfl
example : access1 [protectedMut, raw, root] .read .untagged [10, 8] = none := rfl
example : access1 [protectedMut, raw, root] .write .untagged [10, 8] = none := rfl
example : access1 [protectedMut, raw, root] .read .untagged [10] =
    some (1, [{ protectedMut with permission := .disabled }, raw, root]) := rfl
example : access1 [protectedMut, raw, root] .write (.tagged 3) [10, 8] =
    some (0, [protectedMut, raw, root]) := rfl

-- A SharedRW grant inserts at the boundary without removing, or checking, protected items.
example : retag1 [protectedMut, raw, root] 4 [8] 8 .untagged .twoPhase (.ref true) true =
    some (.tagged 4, [protectedMut, ⟨.sharedRW, .tagged 4, none⟩, raw, root], 5) := rfl
example : retag1 [protectedMut, raw, root] 4 [8] 8 .untagged .fnEntry (.ref false) false =
    some (.tagged 4, [protectedMut, ⟨.sharedRW, .tagged 4, some 8⟩, raw, root], 5) := rfl

-- Raw retags without the Raw kind are no-ops. A Raw retag advances the counter
-- even if insertion deduplicates against the adjacent identical untagged item.
example : retag1 [raw, root] 4 [8] 8 (.tagged 9) .default (.raw true) true =
    some (.tagged 9, [raw, root], 4) := rfl
example : retag1 [raw, root] 4 [8] 8 .untagged .raw (.raw true) true =
    some (.untagged, [raw, root], 5) := rfl

example : retag1 [root] 4 [8] 8 (.tagged 0) .raw (.raw false) true =
    some (.untagged, [⟨.sharedRO, .untagged, none⟩, root], 5) := rfl
example : retag1 [root] 4 [8] 8 (.tagged 0) .fnEntry .box false =
    some (.tagged 4, [⟨.unique, .tagged 4, none⟩, root], 5) := rfl

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
