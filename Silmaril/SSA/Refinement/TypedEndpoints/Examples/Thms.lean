module

public import Silmaril.SSA.Refinement.TypedEndpoints.Thms
public import Silmaril.SSA.Refinement.OpenLock.Standard.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Standard

/-!
# Clients of the five-clause bridge

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3–4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.TypedEndpoints

open Nom SSA.Std Ref Pool OpenLock.Standard

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- I0 for the standard typed machine, including its allowed ghost actions.
Undefined actions can still fault. -/
theorem standard_I0 (a : (modelD16 A).sig.Act) (w : Heap A) :
    (modelD16 A).Mt.step a w ≠ some ∅ :=
  Proofs.standard_I0 a w

/-- P7 for the standard model with the machine and resource laws discharged. -/
theorem standard_equiv {Q : Finset A → Set (X × Part A (Heap A) (Fml A))}
    {Sp : Finset A → Set (Part A (Heap A) (Fml A))} {D : Finset A}
    {c d : Tree (thrSigF A (Fml A) (modelD16 A).sig).R X} {p : Part A (Heap A) (Fml A)}
    (hQ : Monotone Q) (hs : Monotone Sp) (h : (modelD16 A).Mt.TEqRev (thrD16 A).sem Q Sp D c d p) :
    NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem Sp D c d p :=
  equiv_of_teq Heap.w1 (ModelD16.mt_persAct localActD16 Heap.w1)
    mt_equivariantD16 mt_noInventD16 (thrD16 A).sem_smul standard_I0 hQ hs h

/-- Insert a flip with identical branches before the two-lock region.
Even with the new step, stuck is possible at true and impossible at false. -/
theorem rival_endpoints (ℓ m t : A) (ne : ℓ ≠ m) :
    let R := emptyInv A
    let D := insert t ({ℓ, m} ∪ supp R)
    let c := (CTm9BA.choice backward backward).den (locks ℓ m)
    let E := OpenLock.rival (Heap A) PUnit ℓ m R
    let σ := OpenLock.startCfg (Heap A) {ℓ, m} {m} R t c
    Pool.StuckAt (modelD16 A).Mt (thrD16 A).sem E D σ ⟨false⟩ ⟨true⟩ ∧
      ¬ Pool.StuckAt (modelD16 A).Mt (thrD16 A).sem E D σ ⟨false⟩ ⟨false⟩ :=
  Proofs.rival_endpoints ℓ m t ne

end SSA.Refinement.TypedEndpoints
