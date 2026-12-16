module

public import Silmaril.SSA.HoareTransport.Defs
import Silmaril.Proofs.SSA.HoareTransport.Coverage

/-! # Hoare transport by coverage of nominal observations -/

@[expose] public section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed Logic.Hoare.Transport

universe u

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {C D : Type*} {O : Observations A W X C} {N : Observations A W X D}
  {c : C} {P : Set W} {Q : Set (X × W)}

theorem partial_iff : Plain.PartialCorrectness (logic O) P c Q ↔
    ∀ h ∈ P, ∀ g w, Join h g w → O c w ⊆ insert .deadlock (insert .diverge (framed Q g)) :=
  Iff.rfl

/-- Every compatible execution must return with the same frame, up to
renaming of private names. At least one observation must exist. -/
theorem total_iff : Plain.TotalCorrectness (logic O) P c Q ↔
    ∀ h ∈ P, ∀ g w, Join h g w → (O c w).Nonempty ∧ O c w ⊆ framed Q g :=
  Proofs.total_iff

/-- Compilation, or a change of scheduler, may restrict admissible
outcomes. It must not delete all runs on a returning input. -/
def ofCoverage (compile : C → D) (cover : ∀ c w, N (compile c) w ⊆ O c w)
    (progress : ∀ c w, (∃ r, .exit r ∈ O c w) → (N (compile c) w).Nonempty) :
    Refinement (logic O) (logic N) where
  input := id
  output := id
  code := compile
  pre := id
  post := id
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h a ha g w hj := (cover _ w).trans (h a ha g w hj)
  mapTotal h := by exact Proofs.total_of_coverage compile cover progress h

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {σ : St A S X} {w : W} {m : FairPools.Mode}

/-- Adequacy for the actual unrestricted scheduler on all frames. -/
theorem unrestricted_partial (he : M.Equivariant) :
    Plain.PartialCorrectness (unrestricted M X) P σ Q ↔ M.withSched.Triple (run σ) P Q := by
  rw [triple_iff]
  simp only [outcomes_run he]
  rfl

/-- The native progress theorem supplies nonemptiness under no-invention. -/
theorem unrestricted_total (he : M.Equivariant) (hi : M.NoInvent) :
    Plain.TotalCorrectness (unrestricted M X) P σ Q ↔ M.withSched.TripleTotal (run σ) P Q :=
  total_iff.trans (pool_total_iff he hi).symm

end Silmaril.SSA.HoareTransport
