module

public import Silmaril.SSA.Refinement.OpenLock.Standard.Defs
import Silmaril.Proofs.SSA.Refinement.OpenLock.Standard.Den
import Silmaril.Proofs.SSA.Refinement.OpenLock.Standard.Tests
import Silmaril.Proofs.SSA.Refinement.OpenLock.Standard.Choice

/-!
# G4 for standard SSA regions

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3, 4.9,
revision `a2ebf544f396e3308a97fe978015623e04822480`.
Independent proofs on the public pool, standard heap and region denotations.
-/

public section

namespace SSA.Refinement.OpenLock.Standard

open Nom SepAlg Pool Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {ℓ m t : A}

open Observations

/-- The first region takes ℓ before m. -/
theorem forward_den (ℓ m : A) :
    forward.den (locks ℓ m) = pair ℓ m (Tree.ret PUnit.unit) :=
  Proofs.forward_den ℓ m

/-- The second takes m before ℓ at the same valuation. -/
theorem backward_den (ℓ m : A) :
    backward.den (locks ℓ m) = pair m ℓ (Tree.ret PUnit.unit) :=
  Proofs.backward_den ℓ m

/-- G4 with two distinct locks. The endpoint is part of the observation. -/
theorem two_locks (ne : ℓ ≠ m) :
    let γ := locks ℓ m
    let E := rival (Heap A) PUnit ℓ m (emptyInv A)
    let σ := startCfg (Heap A) {ℓ, m} {m} (emptyInv A) t
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (forward.den γ)) ⟨false⟩ ⟨false⟩ ∧
    ¬ StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (backward.den γ)) ⟨false⟩ ⟨false⟩ ∧
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (backward.den γ)) ⟨false⟩ ⟨true⟩ :=
  Proofs.two_locks ne

/-- On the four-clause domain, adding the fifth clause loses both directions. -/
theorem two_orders (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D) :
    let γ := locks ℓ m
    let p := shares (Heap A) {ℓ, m} ∅ (emptyInv A)
    let a := forward.den γ
    let b := backward.den γ
    EquivSRev (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D a b p ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D a b p ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D b a p :=
  Proofs.two_orders ne hl hm

/-- The original left region acquires and releases the lock at index zero. -/
theorem n1L_den (γ : Inputs A) :
    n1L.den γ = acquireN γ.2 (releaseN γ.2 (Tree.ret PUnit.unit)) :=
  Proofs.n1L_den γ

theorem n1R_den (γ : Inputs A) : n1R.den γ = Tree.ret PUnit.unit :=
  Proofs.n1R_den γ

/-- The concrete local part with its level satisfies the original N1 precondition. -/
theorem resource_sat (γ : Inputs A) : resource γ ∈ n1Pre.sat γ :=
  Proofs.resource_sat γ

/-- G4 at the half of the N1 lock. The bare return puts the same part in the outbox. -/
theorem n1_test (γ : Inputs A) :
    let R := invariant γ
    let E := holder (Heap A) PUnit γ.2 R
    let σ := startCfg (Heap A) {γ.2} {γ.2} R t
    StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (n1L.den γ)) .unit .unit ∧
    Ends (modelD16 A).Mt (thrD16 A).sem E D (σ (n1R.den γ)) .unit
      (Cfg.oneRet (table (Heap A) {γ.2} {γ.2} R) t .unit (resource γ).1 none) .unit ∧
    ¬ StuckAt (modelD16 A).Mt (thrD16 A).sem E D (σ (n1R.den γ)) .unit .unit :=
  Proofs.n1_test γ

/-- The one-way four-clause comparison fails with the deadlock clause. -/
theorem n1_orders (γ : Inputs A) (hl : γ.2 ∈ D) :
    LeSRev (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) (resource γ).1 ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅)
      D (n1L.den γ) (n1R.den γ) (resource γ).1 :=
  Proofs.n1_orders γ hl

/-- The original N1 choice can take its waiting branch and deadlock. -/
theorem n1_choice_stuck (γ : Inputs A) :
    StuckAt (modelD16 A).Mt (thrD16 A).sem (holder (Heap A) PUnit γ.2 (invariant γ)) D
      (startCfg (Heap A) {γ.2} {γ.2} (invariant γ) t ((CTm9BA.choice n1L n1R).den γ)) .unit .unit :=
  Proofs.n1_choice_stuck γ

/-- A possible return on the other branch does not mask the stuck endpoint. -/
theorem n1_choice_not_le (γ : Inputs A) :
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D
      ((CTm9BA.choice n1L n1R).den γ) (n1R.den γ) (resource γ).1 :=
  Proofs.n1_choice_not_le γ

/-- Compare the actual N1 equation at the same admissible local resource and names. -/
theorem n1_choice_orders (γ : Inputs A) (hg : supp γ ⊆ D) (hp : supp (resource γ).1 ⊆ D) :
    let c := (CTm9BA.choice n1L n1R).den γ
    EquivSRev (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D c (n1R.den γ) (resource γ).1 ∧
    ¬ Order (modelD16 A).Mt (thrD16 A).sem {dead} (fun _ => ∅) D c (n1R.den γ) (resource γ).1 :=
  ⟨(n1_le γ (resource γ) (resource_sat γ) D hg hp).2.2, n1_choice_not_le γ⟩

end

end SSA.Refinement.OpenLock.Standard
