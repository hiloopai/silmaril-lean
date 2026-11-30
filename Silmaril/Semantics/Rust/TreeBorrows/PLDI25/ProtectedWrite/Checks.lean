module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

private def activeEntries (off : Int) : Option LazyPermission :=
  if off = -1 ∨ off = 0 then some ⟨.initialized, .active⟩ else none

private def root : Sparse.Item := ⟨⟨7, [], none, .disabled⟩, activeEntries⟩
private def writer : Sparse.Item := ⟨⟨42, [7], some ⟨0, .strong⟩, .reserved false⟩, activeEntries⟩

private def cousin : Sparse.Item :=
  ⟨⟨51, [7], none, .reserved false⟩, fun off =>
    if off = 1 then some ⟨.lazy, .reserved true⟩ else none⟩

private def child : Sparse.Item := ⟨⟨52, [7, 42], none, .disabled⟩, fun _ => none⟩
private def grandchild : Sparse.Item := ⟨⟨53, [7, 42, 52], none, .frozen⟩, fun _ => none⟩
private def tree : Sparse.Tree := [root, writer, cousin, child, grandchild]
private def place : Sparse.Place := ⟨(1, -1), 42, 2⟩

-- Both covered offsets materialize the cousin and descendant's Disabled entries.
-- The explicit entry beyond the end of the range is preserved.
#guard
  match write tree [0] place with
  | some next =>
    let permissions (off : Int) := next.drop 2 |>.map (fun item => item.entries off)
    permissions (-1) == List.replicate 3 (some ⟨.lazy, .disabled⟩) &&
      permissions 0 == List.replicate 3 (some ⟨.lazy, .disabled⟩) &&
      permissions 1 == [some ⟨.lazy, .reserved true⟩, none, none]
  | none => false

example (next : Sparse.Tree) (step : write tree [0] place = some next) :
    SparseTreeEqual [0] .forwards next tree := by
  apply sparseTreeEqual_after_source_write (place := place) (accessed := writer)
  · decide
  · rfl
  · decide
  · rfl
  · intro tag mem strict
    change tag ∈ [[7], [7, 42], [7, 51], [7, 42, 52], [7, 42, 52, 53]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · exact ⟨[7, 42, 52], by decide, rfl, List.prefix_refl _⟩
    · exact ⟨[7, 42, 52], by decide, rfl, ⟨[53], rfl⟩⟩
  · intro off covered node mem
    change off ∈ [-1, 0] at covered
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases covered with rfl | rfl <;>
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact True.intro
  · exact step

#guard (write tree [0] { place with tag := 99 }).isNone
#guard (write tree [0] { place with tag := 99, size := 0 }).isSome

-- A write succeeds after the writer's call has ended, but the old lazy cousin
-- then has no active witness for pseudo-disablement.
private theorem noDisabledBefore (node : Node) (mem : node ∈ [root, writer, cousin].map
    (Sparse.Item.project (-1))) :
    ¬ IsDisabled [] ([root, writer, cousin].map (Sparse.Item.project (-1))) node.tag node.perm := by
  intro disabled
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · change IsDisabled [] _ _ ⟨.initialized, .active⟩ at disabled
    cases disabled
  · change IsDisabled [] _ _ ⟨.initialized, .active⟩ at disabled
    cases disabled
  · change IsDisabled [] _ _ ⟨.lazy, .reserved false⟩ at disabled
    cases disabled with
    | lazy pseudo =>
      cases pseudo with
      | cousin witness _ _ _ active _ _ =>
        cases h : witness.protector <;> simp [protectorActive, h] at active

example :
    ∃ next,
      (Tree.applyAccess ([root, writer, cousin].map (Sparse.Item.project (-1))) []
        writer.info.path .write = some next) ∧
      ¬ TreeEqual [] .forwards ([root, writer, cousin].map (Sparse.Item.project (-1))) next := by
  let source := [root, writer, cousin].map (Sparse.Item.project (-1))
  let old := cousin.project (-1)
  let disabled : Node := { old with perm := ⟨.lazy, .disabled⟩ }
  let next := [root.project (-1), writer.project (-1), disabled]
  refine ⟨next, rfl, ?_⟩
  intro eq
  have perms := (eq.permissions old (by simp [old]) disabled (by simp [next]) rfl).2
  change PermEqUpTo [] source next old.tag old.protector .forwards
    ⟨.lazy, .reserved false⟩ ⟨.lazy, .disabled⟩ at perms
  cases perms with
  | pseudoDisabled before _ => exact noDisabledBefore old (by simp [old]) (.lazy before)
  | disabledParent _ before _ _ =>
    obtain ⟨node, mem, tag, _, h⟩ := before
    rw [← tag] at h
    exact noDisabledBefore node mem h
  | directional _ sim => cases sim

-- Dropping the direct-child condition lets the extra write disable a child
-- whose foreign accesses were irrelevant to the writer's own protection.
private def liveChild : Sparse.Item := ⟨⟨52, [7, 42], none, .reserved false⟩, fun _ => none⟩

#guard
  let before := [root, writer, liveChild].map (Sparse.Item.project (-1))
  (Tree.applyAccess before [0] liveChild.info.path .read).isSome &&
    match Tree.applyAccess before [0] writer.info.path .write with
    | some after => (after.applyAccess [0] liveChild.info.path .read).isNone
    | none => false

-- With a live protector on an initialized cousin, the foreign write fails.
private def initializedCousin : Sparse.Item :=
  ⟨⟨51, [7], some ⟨1, .weak⟩, .reserved false⟩, fun off => (activeEntries off).map fun p => { p with permission := .reserved false }⟩

#guard (write [root, writer, initializedCousin] [0, 1] place).isNone

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite
