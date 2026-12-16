module

public import Silmaril.SSA.RALockTranslation.Source.Thms
public import Silmaril.SSA.Krishnaswami.Model.LockNames.Thms

/-! Repeated acquisition of Neel Krishnaswami's two-cell hidden-pointer lock.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Load the head pointer in the source heap. -/
noncomputable def headRead (x : A) : Tree (heapSig A).R (Val A) :=
  Tree.op (⟨.read, x⟩ : (heapSig A).Act)

/-- The hidden name may escape without ownership of its cell. -/
def pointerPost (x : A) : Set (Val A × Heap A) :=
  {p | (∃ a, a ≠ x ∧ p.1 = .name a) ∧ p.2 = Heap.empty}

/-- First release, then acquire the list again using the returned private view. -/
noncomputable def readTwice (l τ x : A) : Tree (raLockSig A (Val A) One).R (Val A × A) :=
  let read := locked (El := One) (i := ()) (resource l (listFam x)) l (headRead x)
  (read τ).bind fun p => read p.2

end SSA.RALockTranslation
