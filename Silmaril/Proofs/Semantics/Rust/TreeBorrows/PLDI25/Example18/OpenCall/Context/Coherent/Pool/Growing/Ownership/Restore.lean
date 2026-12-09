module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel overwrite seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent (Edge Trace bind_edge)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.PhaseScheduler.Peer (Permit)

variable {view : HeapletView} {assigned : Assignment} {i : Nat}
variable {rel : ScalarRel} {owners : CallMap}
variable {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar}
variable {t s t' s' : Sparse.State}

theorem permit (owned : LocalByte view assigned i block tag old s) :
    Permit ⟨(block, 0), tag, 1⟩ s := by
  refine ⟨rfl, ⟨old, owned.byte⟩, [Entry.Allocation.root tag], owned.root, ?_⟩
  simp [ProtectedWrite.write, ProtectedWrite.writeItem, ProtectedWrite.writeAt, Sparse.Place.offsets,
    Sparse.Item.effective, Entry.Allocation.root, Sparse.ItemInfo.path, accessRelation, protectorActive,
    applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  funext off
  by_cases zero : off = 0 <;> simp [zero]

theorem state_after_effect (effect : Effect view assigned i t s t' s')
    (before : StateRel rel view owners t s) : StateRel rel view owners t' s' := by
  cases effect with
  | pure => exact before
  | @write b tag old value owned =>
    refine { before with heapDomain := fun l => (OpenCall.overwrite_domain owned.byte value l).trans (before.heapDomain l)
                         heap := ?_ }
    intro l allocated
    by_cases atByte : l = (b, 0)
    · subst l
      exact .inr (.inl owned.localAt)
    · simpa [PublicAt, overwrite, atByte] using before.heap l allocated

theorem wf_after_effect (effect : Effect view assigned i t s t' s') (wf : Source.StateWF s) :
    Source.StateWF s' := by
  cases effect with
  | pure => exact wf
  | write owned => exact OpenCall.overwrite_wf wf owned.byte

theorem effect_frame (effect : Effect view assigned i t s t' s') :
    t' = t ∧ SiblingFrame assigned i s s' := by
  cases effect with
  | pure => exact ⟨rfl, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | @write b tag old value owned =>
    refine ⟨rfl, fun j sibling apart held => ⟨rfl, fun off => ?_⟩⟩
    have separate : sibling ≠ b := by
      rintro rfl
      exact apart (Option.some.inj (held.symm.trans owned.owned))
    simp [overwrite, separate]

theorem effect_foreign_byte {j : Nat}
    (effect : Effect view assigned i t s t' s') (apart : j ≠ i)
    (sibling : LocalByte view assigned j block tag old s) :
    LocalByte view assigned j block tag old s' := by
  obtain ⟨tree, heap⟩ := (effect_frame effect).2 j block apart sibling.owned
  exact { sibling with byte := (heap 0).trans sibling.byte, root := tree.trans sibling.root }

theorem written_byte (owned : LocalByte view assigned i block tag old s) (value : Sparse.Scalar) :
    LocalByte view assigned i block tag value (overwrite s (block, 0) value) :=
  { owned with byte := by simp [overwrite] }

private theorem write_edge {program : Program}
    (owned : LocalByte view assigned i block tag old s) (value : Sparse.Scalar) (tail : Source.Expr) :
    Source.PrimStep (Entry.Allocation.Head program)
      (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) tail) s
      (seq (.val [.poison]) tail) (overwrite s (block, 0) value) [] := by
  obtain ⟨tree, lookup, access⟩ := (permit owned).fixedTree
  exact ⟨[.letRhs none tail], _, _, rfl, rfl, .entry (.openCall (OpenCall.fixed_write rfl owned.byte lookup access))⟩

theorem restore_write {program : Program} {tail out : Source.Expr}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s)
    (actual : Edge program (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) tail, s) (out, s')) :
    out = seq (.val [.poison]) tail ∧ s' = overwrite s (block, 0) value ∧
      Restored rel view owners assigned i block tag value t s s' := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Entry.Scheduled.primitive_unique (write_edge owned value tail) actual)
  have effect : Effect view assigned i t s t (overwrite s (block, 0) value) := .write owned
  exact ⟨rfl, rfl, ⟨state_after_effect effect before, wf_after_effect effect wf,
    written_byte owned value, (effect_frame effect).2, effect⟩⟩

theorem replay_owned_write {program : Program} {tail : Source.Expr}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s) (value : Sparse.Scalar) :
    let back := overwrite s (block, 0) value
    Trace program 2 (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) tail, s) (tail, back) ∧
      Restored rel view owners assigned i block tag value t s back := by
  intro back
  have step := allocation_step (write_edge (program := program) owned value tail)
  have restored := (restore_write before wf owned step).2.2
  have bind := allocation_step (bind_edge (program := program) none (.val [.poison]) tail back)
  exact ⟨⟨_, back, step, tail, back, bind, rfl, rfl⟩, restored⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
