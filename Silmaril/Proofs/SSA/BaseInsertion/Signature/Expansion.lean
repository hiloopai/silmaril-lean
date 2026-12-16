module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
public import Silmaril.SSA.ImplementationMaps.Expansion.Thms

/-! # Identifying the two allocators in trees of the actual machine -/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref ImplementationMaps

variable {N : Type} [DecidableEq N] [Infinite N]

abbrev implement : Code (model N).sig (Std.model N).sig
  | ⟨.inl f, a⟩ => Tree.op (⟨.inl f.impl, a⟩ : (Std.model N).sig.Act)
  | ⟨.inr k, a⟩ => Tree.op (⟨.inr k, a⟩ : (Std.model N).sig.Act)

private theorem natural : Natural (𝔸 := N) (implement (N := N)) := by
  rintro π ⟨f | k, a⟩
  · exact (Tree.smul_op (S := (Std.model N).sig) π ⟨.inl f.impl, a⟩).symm
  · exact (Tree.smul_op (S := (Std.model N).sig) π ⟨.inr k, a⟩).symm

private theorem op_preserves (a : (model N).sig.Act) :
    Preserves (Std.model N).M (model N).M (Tree.op a) (implement a) := by
  intro w h
  obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp (fun e => h (Machine.faults_op_iff.mpr e))
  have t : (Std.model N).M.OutIs (implement a) w O := by
    rcases a with ⟨f | k, b⟩
    · exact Machine.outIs_op (M := (Std.model N).M) (a := ⟨.inl f.impl, b⟩) ho
    · exact Machine.outIs_op (M := (Std.model N).M) (a := ⟨.inr k, b⟩) (by cases k <;> exact ho)
  have s := Machine.outIs_op ho
  exact (out_iff h).mpr ⟨t.1, fun o => (s.2.2 o).trans (t.2.2 o).symm,
    ⟨fun z => (s.2.1 z).elim, fun z => (t.2.1 z).elim⟩⟩

theorem project_out {X : Type} [Nominal N X] {e : (model N).T X} {s : Finset N}
    (he : Supports (↑s : Set N) e) :
    Preserves (Std.model N).M (model N).M e (expand implement e) :=
  expansion (Machine.withGhost_equivariant equivariant) (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (Machine.withGhost_noInvent Std.noInvent Heap.w1)
    natural op_preserves he

end SSA.BaseInsertion.Signature.Proofs
