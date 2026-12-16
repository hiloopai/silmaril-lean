module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Tables
import Silmaril.Proofs.SSA.Refinement.OpenLock.Correspondence.Rival

/-! Transfer the three endpoint facts to the original G4 rival, table and lock cells. -/

public section

namespace SSA.Refinement.OpenLock.Correspondence.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p g g' : Part A W F}

theorem pair_at_acq (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m)
    (r : Tree (thrSigF A F S).R X) :
    let pt := fun b b' => cell2 W ℓ (halfCell b R) m (halfCell b' R)
    let E := Pool.Env.acq X ℓ (pt false true) (pt true true)
    let σ := fun c => Cfg.one (tbl2 ℓ R m R) t c (pt false false) none
    Pool.StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ := by
  have h := pair_test (M := M) (r := r) (D := D) (t := t) pr ok ne
  dsimp only [rival, startCfg] at h
  rw [table_two ne, shares_two, shares_two, shares_two] at h
  rw [show decide (ℓ ∈ ({m} : Finset A)) = false by simp [ne],
      show decide (m ∈ ({m} : Finset A)) = true by simp,
      show decide (ℓ ∈ ({ℓ, m} : Finset A)) = true by simp,
      show decide (m ∈ ({ℓ, m} : Finset A)) = true by simp] at h
  simp at h
  exact ⟨(at_iff dead _ _ _).mp h.1,
    fun hb => h.2.1 ((at_iff dead _ _ _).mpr hb), (at_iff dead _ _ _).mp h.2.2⟩

end SSA.Refinement.OpenLock.Correspondence.Proofs
