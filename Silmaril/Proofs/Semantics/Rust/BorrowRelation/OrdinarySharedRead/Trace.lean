module

public import Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Defs
-- Compute the canonical retag and read behind Tree Borrows' public state interface.
import all Silmaril.Semantics.Rust.TreeBorrows.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead

open Silmaril.Semantics.Rust
open Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead
open StackedBorrows

theorem wordOfByte_toNat (byte : UInt8) : (wordOfByte byte).toNat = byte.toNat := by
  rw [wordOfByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans byte.toNat_lt (by decide)

theorem stack_access {stack : POPL20.Stack} {tag : Nat} (top : TopShared stack tag)
    (calls : POPL20.ActiveCalls) : POPL20.AccessRel stack .read (.tagged tag) calls 0 stack := by
  obtain ⟨permission, protector, below, shared, rfl⟩ := top
  refine ⟨[], ⟨permission, .tagged tag, protector⟩, below, ⟨rfl, ?_, by simp⟩,
    rfl, by simp, rfl⟩
  rcases shared with rfl | rfl <;> simp [POPL20.Item.matches, POPL20.Permission.grants]

private def sharedTree (byte : UInt8) : TreeBorrows.State :=
  ⟨byte, [(treeTag, .frozen), (.root, .unique)]⟩

private theorem shared_retag (byte : UInt8) :
    (TreeBorrows.State.initial byte).step (.retag .root .shared) =
      .ok (sharedTree byte, .retagged treeTag) := rfl

theorem tree_shared_exists (byte : UInt8) : ∃ tree,
    (TreeBorrows.State.initial byte).step (.retag .root .shared) =
      .ok (tree, .retagged treeTag) := ⟨sharedTree byte, shared_retag byte⟩

private theorem tree_read {byte : UInt8} {tree : TreeBorrows.State}
    (shared : (TreeBorrows.State.initial byte).step (.retag .root .shared) =
      .ok (tree, .retagged treeTag)) : tree.step (.read treeTag) = .ok (tree, .read byte) := by
  rw [shared_retag] at shared
  have h : sharedTree byte = tree := congrArg Prod.fst (Except.ok.inj shared)
  subst tree
  rfl

private theorem belt_read {belt : RustBelt.State} {location : RustBelt.Location}
    {handle : RustBelt.Handle} {word : RustBelt.Word}
    (slot : belt.ordinaryWord location = some word)
    (lookup : belt.handles[handle]? = some location) :
    RustBelt.step belt ⟨handle, .read⟩ = .ok (belt, .value word) := by
  unfold RustBelt.State.ordinaryWord at slot
  split at slot <;> simp_all [RustBelt.step]

private theorem belt_run {belt : RustBelt.State} {location : RustBelt.Location} {byte : UInt8}
    (slot : belt.ordinaryWord location = some (wordOfByte byte))
    (handles : List RustBelt.Handle) (admitted : HandlesAt belt location handles) :
    RustBelt.run belt (handles.map (fun handle => ⟨handle, .read⟩)) =
      .ok (belt, (List.replicate handles.length byte).map (fun b => .value (wordOfByte b))) := by
  induction handles with
  | nil => rfl
  | cons handle rest ih =>
    have first := belt_read slot (admitted handle (by simp))
    have tail := ih (fun h mem => admitted h (List.mem_cons_of_mem _ mem))
    simp [RustBelt.run, first, tail, List.replicate_succ]

private theorem stack_run {stack : POPL20.Stack} {tag : Nat} (top : TopShared stack tag)
    (byte : UInt8) (calls : POPL20.ActiveCalls) (count : Nat) :
    stackReads byte calls tag stack count = .some (stack, List.replicate count byte) := by
  have access := POPL20.access1_eq_some_iff.mpr (stack_access top calls)
  have read : stackRead byte calls tag stack = some (stack, byte) := by
    rw [stackRead, access]
    rfl
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [stackReads, read]
    change (do
      let (final, values) ← stackReads byte calls tag stack count
      pure (final, byte :: values)) = _
    rw [ih]
    rfl

private theorem tree_run {tree : TreeBorrows.State} {byte : UInt8}
    (read : tree.step (.read treeTag) = .ok (tree, .read byte))
    (handles : List RustBelt.Handle) :
    tree.run (handles.map (fun _ => .read treeTag)) =
      .ok (tree, (List.replicate handles.length byte).map TreeBorrows.Observation.read) := by
  induction handles with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.map_cons, TreeBorrows.State.run, read]
    change (do
      let (final, observations) ← tree.run (rest.map (fun _ => .read treeTag))
      pure (final, TreeBorrows.Observation.read byte :: observations)) = _
    rw [ih]
    rfl

theorem agreement {belt : RustBelt.State} {location : RustBelt.Location}
    {stack : POPL20.Stack} {tag : Nat} {byte : UInt8} {tree : TreeBorrows.State}
    (related : Related belt location stack tag byte tree) (calls : POPL20.ActiveCalls)
    (handles : List RustBelt.Handle) (admitted : HandlesAt belt location handles) :
    let bytes := List.replicate handles.length byte
    RustBelt.run belt (handles.map (fun handle => ⟨handle, .read⟩)) =
        .ok (belt, bytes.map (fun b => .value (wordOfByte b))) ∧
      stackReads byte calls tag stack handles.length = some (stack, bytes) ∧
      tree.run (handles.map (fun _ => .read treeTag)) =
        .ok (tree, bytes.map TreeBorrows.Observation.read) :=
  ⟨belt_run related.ordinary handles admitted, stack_run related.topShared byte calls _,
    tree_run (tree_read related.treeShared) handles⟩

end Silmaril.Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead
