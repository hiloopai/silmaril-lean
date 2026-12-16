module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.HeapAlongSteps

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The steps of the heap actions -/

theorem step_read_iffD16 {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (modelD16 𝔸).Mt.Step (Tree.op (readAD16 l)) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w :=
  proof_step_read_iffD16

theorem step_write_iffD16 {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (modelD16 𝔸).Mt.Step (Tree.op (writeAD16 l v)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.set l v :=
  proof_step_write_iffD16

theorem step_alloc_iffD16 {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (modelD16 𝔸).Mt.Step (Tree.op (allocAD16 v)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ x ∉ supp v ∧ w' = w.set x v :=
  proof_step_alloc_iffD16

theorem step_free_iffD16 {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (modelD16 𝔸).Mt.Step (Tree.op (freeAD16 l)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l :=
  proof_step_free_iffD16

end Std

end SSA
