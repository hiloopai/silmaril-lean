module

public import Silmaril.SSA.RALockTranslation.Forget.Thms
public import Silmaril.SSA.RALockTranslation.Read.Thms

/-! A fresh allocation can collide with a pointer received later.
A new counterexample on Neel Krishnaswami's heap thread machines,
parallel §§8.7–8. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Allocate a private cell with value 1. -/
noncomputable def allocateOne (A : Type) : Tree (heapSig A).R A :=
  Tree.op (⟨.alloc, .num 1⟩ : (heapSig A).Act)

/-- Allocate, then take a one-cell lock, read it and release it. -/
noncomputable def allocateThenTake (x : A) : Tree (trackedSig A).R (Val A) :=
  (trackedBody (allocateOne A)).bind fun _ => trackedSection (heapFamily (cellInv x)) (headRead x)

/-- The returned value does not name the sole private location. -/
def privateFresh (A : Type) [DecidableEq A] : Set (Val A × Heap A) :=
  {z | ∃ b, z.2 = Heap.single b (.num 1) ∧ z.1 ≠ .name b}

/-- Compile the two blocks at a fixed thread key using the
single-cell registry. -/
noncomputable def reservedAllocateThenTake (l τ x : A) : Tree (raLockSig A (Val A) One).R (Val A) :=
  (body One τ (allocateOne A)).bind fun _ =>
    reservedBlock (cellRegistry l x) τ [()] [()] (headRead x)

end SSA.RALockTranslation
