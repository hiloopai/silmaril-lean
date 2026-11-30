module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

open ProtectedWrite

private def activeEntries (off : Int) : Option LazyPermission :=
  if off = -1 ∨ off = 0 then some ⟨.initialized, .active⟩ else none

private def root : Sparse.Item := ⟨⟨7, [], none, .disabled⟩, activeEntries⟩
private def writer : Sparse.Item := ⟨⟨42, [7], some ⟨0, .strong⟩, .reserved false⟩, activeEntries⟩
private def cousin : Sparse.Item :=
  ⟨⟨51, [7], none, .frozen⟩, fun off =>
    if off = 1 then some ⟨.lazy, .reserved true⟩ else none⟩
private def child : Sparse.Item := ⟨⟨52, [7, 42], none, .reserved false⟩, fun _ => none⟩
private def otherRoot : Sparse.Item := ⟨⟨8, [], none, .disabled⟩, activeEntries⟩

private def state : Sparse.State :=
  ⟨fun loc => if loc = (1, -1) then some (.integer 17) else none,
    fun b => if b = 1 then some [root, writer, cousin, child]
      else if b = 2 then some [otherRoot] else none,
    [0, 1], 53, 2⟩

private def plan : EndPlan :=
  ⟨[1], fun b => if b = 1 then [-1, 0, 1] else []⟩

-- The exit writes both initialized offsets while the call is active.
-- The strict descendant retains its permission, even when it is materialized.
-- The empty snapshot at offset 1 leaves the explicit entries alone.
#guard
  match endCall state 0 plan with
  | none => false
  | some next =>
    next.calls == [1] && next.nextTag == 53 && next.nextCall == 2 &&
    next.heap (1, -1) == some (.integer 17) &&
    (next.blocks 2).map (List.map (Sparse.Item.project (-1))) ==
      some [otherRoot.project (-1)] &&
    match next.blocks 1 with
    | none => false
    | some tree =>
      let entries (off : Int) := (tree.drop 2).map (fun item => item.entries off)
      entries (-1) == [some ⟨.lazy, .disabled⟩, some ⟨.lazy, .reserved false⟩] &&
        entries 0 == entries (-1) &&
        entries 1 == [some ⟨.lazy, .reserved true⟩, none]

private def readTag : Sparse.Item :=
  ⟨⟨42, [7], some ⟨0, .weak⟩, .frozen⟩, fun off =>
    if off = 0 then some ⟨.initialized, .frozen⟩ else none⟩

private def liveCousin : Sparse.Item :=
  ⟨⟨51, [7], some ⟨1, .weak⟩, .reserved false⟩, fun off =>
    if off = 0 then some ⟨.initialized, .reserved false⟩ else none⟩

-- A non-Active initialized protector issues a read, which conflicts the
-- protected cousin's reservation. An Active writer fails on that same cousin.
#guard
  ((endTree [root, readTag, liveCousin] [0, 1] 0 [0]).map fun tree =>
    tree[2]?.bind (fun item => item.entries 0)) ==
    some (some ⟨.initialized, .reserved true⟩)

#guard (endTree [root, writer, liveCousin] [0, 1] 0 [0]).isNone
#guard (endCall state 2 plan).isNone

private def ancestorNode : Node := ⟨[7], none, ⟨.initialized, .active⟩⟩
private def activeNode : Node := ⟨[7, 42], some ⟨0, .strong⟩, ⟨.initialized, .active⟩⟩
private def lazyCousin : Node := ⟨[7, 51], none, ⟨.lazy, .frozen⟩⟩
private def disabledCousin : Node := { lazyCousin with perm := ⟨.lazy, .disabled⟩ }
private def left : Tree := [ancestorNode, activeNode, lazyCousin]
private def right : Tree := [ancestorNode, activeNode, disabledCousin]

example : ∃ l r, left.endCall [0, 1] 0 = some (l, [1]) ∧
    right.endCall [0, 1] 0 = some (r, [1]) ∧ TreeEqual [1] .forwards l r := by
  apply tree_endCall_match (writer := some activeNode.tag) (by decide)
  · refine ⟨rfl, ?_⟩
    intro a ha b hb same
    simp only [left, right, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, .refl _⟩
      | contradiction
      | exact ⟨rfl, .pseudoDisabled
          (.cousin activeNode .frozen (by simp [left]) rfl rfl rfl (by simp)) .disabled⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [Tree.protectorEndAccesses, left, ancestorNode, activeNode, lazyCousin]
    · intro via hv node hn pref
      have same : activeNode.tag = via := by simpa using hv
      subst via
      simp only [left, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · rfl
      · rfl
      · have impossible : ¬ lazyCousin.tag <+: activeNode.tag := by decide
        contradiction
    · intro via hv node hn rel init
      have same : activeNode.tag = via := by simpa using hv
      subst via
      simp only [left, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · contradiction
      · contradiction
      · rfl

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd
