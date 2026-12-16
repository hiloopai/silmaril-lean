module

public import Silmaril.SSA.KrishnaswamiSyntax.Std.HeapAlongSteps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Std.HeapAlongSteps

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/HeapAlongSteps.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The steps of the heap actions -/

theorem step_read_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (readA l)) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w :=
  proof_step_read_iff

theorem step_write_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.set l v :=
  proof_step_write_iff

theorem step_alloc_iff {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (allocA v)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ x ∉ supp v ∧ w' = w.set x v :=
  proof_step_alloc_iff

theorem step_free_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (freeA l)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l :=
  proof_step_free_iff

end SC.Std

end SSA.Interpreted
