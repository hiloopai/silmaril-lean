module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Restore
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Adapter
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Split
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

open OpenCall (Program ScalarRel overwrite seq)
open Coherent (Edge Trace)
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible)
open Entry.Interleaved.FinitePools

variable {view : HeapletView} {assigned : Assignment} {i : Nat}
variable {rel : ScalarRel} {owners : CallMap}
variable {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar}
variable {t s t' s' : Sparse.State}

/-- Derive the operational write permit from the owned root and allocated byte. -/
theorem permit (owned : LocalByte view assigned i block tag old s) :
    PhaseScheduler.Peer.Permit ⟨(block, 0), tag, 1⟩ s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.permit owned

/-- Restore the forward state relation after the owned source overwrite. -/
theorem state_after_effect (effect : Effect view assigned i t s t' s')
    (before : StateRel rel view owners t s) : StateRel rel view owners t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.state_after_effect effect before

theorem wf_after_effect (effect : Effect view assigned i t s t' s') (wf : Source.StateWF s) :
    Source.StateWF s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.wf_after_effect effect wf

/-- Derive the exact foreign block frame. -/
theorem effect_frame (effect : Effect view assigned i t s t' s') :
    t' = t ∧ SiblingFrame assigned i s s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.effect_frame effect

/-- Transport a sibling fragment through an actual admitted write. -/
theorem effect_foreign_byte {j : Nat}
    (effect : Effect view assigned i t s t' s') (apart : j ≠ i)
    (sibling : LocalByte view assigned j block tag old s) :
    LocalByte view assigned j block tag old s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.effect_foreign_byte effect apart sibling

/-- Update the selected fragment to the stored scalar. -/
theorem written_byte (owned : LocalByte view assigned i block tag old s) (value : Sparse.Scalar) :
    LocalByte view assigned i block tag value (overwrite s (block, 0) value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.written_byte owned value

/-- Invert the actual store and restore the state relation, well-formedness, and ownership fragments. -/
theorem restore_write {program : Program} {tail out : Source.Expr}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s)
    (actual : Edge program (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) tail, s) (out, s')) :
    out = seq (.val [.poison]) tail ∧ s' = overwrite s (block, 0) value ∧
      Restored rel view owners assigned i block tag value t s s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.restore_write before wf owned actual

/-- Execute the store and discard using the restored world and derived effect. -/
theorem replay_owned_write {program : Program} {tail : Source.Expr}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s) (value : Sparse.Scalar) :
    let back := overwrite s (block, 0) value
    Trace program 2 (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) tail, s) (tail, back) ∧
      Restored rel view owners assigned i block tag value t s back :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.replay_owned_write before wf owned value

variable {target source : Program}

/-- Administrative components that retain the projected state relation and source well-formedness. -/
def slots (target source : Program) (rel : ScalarRel) (view : HeapletView)
    (owners : CallMap) (assigned : Assignment) (i : Nat) : Component target source Eq :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.slots target source rel view owners assigned i

/-- Every admitted component effect is pure or an owned local overwrite. -/
theorem effect_iff {i : Nat} {t s u v : Sparse.State} :
    (slots target source rel view owners assigned i).effect t s u v ↔ Effect view assigned i t s u v :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.effect_iff

/-- Derive compatibility of the owned components from restoration. -/
theorem compatible : Compatible (slots target source rel view owners assigned) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.compatible

/-- An equal returned value is certified in the restored world. -/
theorem result_at {size i rank : Nat} {t s : Sparse.State} (v : Source.Result)
    (related : StateRel rel view owners t s) (wf : Source.StateWF s) :
    At (slots target source rel view owners assigned) size i rank t s (asThread v.toExpr) (asThread v.toExpr) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.result_at v related wf

/-- Build the replay certificate from ownership and indexed post-store continuations. -/
theorem certify_owned_fork {size i rank : Nat} {t s : Sparse.State} {pt ps ct cs : Source.Expr}
    {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s)
    (parent : ∀ {u v}, StateRel rel view owners u v → Source.StateWF v →
      LocalByte view assigned i block tag value v →
      At (slots target source rel view owners assigned) size i rank u v (asThread pt) (asThread ps))
    (childRank : Nat → Nat)
    (child : ∀ {u v}, StateRel rel view owners u v → Source.StateWF v → ∀ j, size ≤ j →
      At (slots target source rel view owners assigned) size j (childRank j) u v (asThread ct) (asThread cs)) :
    At (slots target source rel view owners assigned) size i rank t s
      (asThread (seq (.fork ct) pt))
      (asThread (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) (seq (.fork cs) ps))) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.certify_owned_fork before wf owned parent childRank child

/-- Move a parent fragment to the child or retain it at the parent according to the split. -/
theorem split_byte {view : HeapletView} {assigned : Assignment} {parent fresh : Nat}
    {child : Block → Bool} {block : Block} {tag : Sparse.NumericTag}
    {value : Sparse.Scalar} {state : Sparse.State} (held : LocalByte view assigned parent block tag value state) :
    LocalByte view (split assigned parent fresh child) (if child block then fresh else parent) block tag value state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.split_byte held

/-- Every foreign fragment retains its index under the transfer. -/
theorem split_sibling {view : HeapletView} {assigned : Assignment} {parent fresh i : Nat}
    {child : Block → Bool} {block : Block} {tag : Sparse.NumericTag}
    {value : Sparse.Scalar} {state : Sparse.State} (other : i ≠ parent)
    (held : LocalByte view assigned i block tag value state) :
    LocalByte view (split assigned parent fresh child) i block tag value state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.split_sibling other held

/-- Install the split assignment at the actual appended slot in the unchanged physical state. -/
theorem split_at_fork {program : Program} {p p' : Example18.Pool} {i : Nat}
    {child parent : Source.Expr} {spawned : List Source.Expr}
    {assigned : Assignment} (inside : AssignedWithin assigned p) (transfer : Block → Bool)
    (atParent : p.threads[i]? = some (.inl (seq (.fork child) parent)))
    (actual : Fork.Step program p i spawned p') :
    spawned = [child] ∧ p'.state = p.state ∧ p'.threads[p.threads.length]? = some (asThread child) ∧
      AssignedWithin (split assigned i p.threads.length transfer) p' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.split_at_fork inside transfer atParent actual

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
