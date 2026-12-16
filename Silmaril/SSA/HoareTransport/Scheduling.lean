module

public import Silmaril.SSA.HoareTransport.Coverage
import Silmaril.Proofs.SSA.HoareTransport.Scheduling

/-!
# Transport from unrestricted to weakly and strongly fair SSA schedules

These are the deadline schedules of `SSA.FairPools`, applied to
Neel Krishnaswami's pools. No change of frame or exit representation
is hidden in the scheduler comparison.
-/

@[expose] public section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed Logic.Hoare.Transport

universe u

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {σ : St A S X} {w : W} {m : FairPools.Mode}
  {P : Set W} {Q : Set (X × W)}

/-- A maximal observation exists for either fair policy. -/
theorem fair_nonempty : (fair M m σ w).Nonempty :=
  Proofs.fair_nonempty

theorem fair_subset_pool (he : M.Equivariant) : fair M m σ w ⊆ pool M σ w := by
  rw [fair_eq he]
  exact fun _ h => h.1

/-- The fair history extension supplies a raw observation without
a separate hypothesis on name generation. -/
theorem raw_nonempty (he : M.Equivariant) : (pool M σ w).Nonempty :=
  (fair_nonempty (m := .strong)).mono (fair_subset_pool he)

/-- Nonemptiness follows from the scheduler itself. -/
theorem unrestricted_total (he : M.Equivariant) :
    Plain.TotalCorrectness (unrestricted M X) P σ Q ↔ M.withSched.TripleTotal (run σ) P Q := by
  rw [tripleTotal_iff, total_iff]
  simp only [outcomes_run he, raw_nonempty he, true_and]

theorem strong_subset_weak : fair M .strong σ w ⊆ fair M .weak σ w :=
  Proofs.strong_subset_weak

def toFair (he : M.Equivariant) (m : FairPools.Mode) :
    Refinement (unrestricted M X) (scheduled M X m) :=
  ofCoverage id (fun _ _ => fair_subset_pool he) (fun _ _ _ => fair_nonempty)

def weakToStrong (M : Machine A S W) :
    Refinement (scheduled M X .weak) (scheduled M X .strong) :=
  ofCoverage id (fun _ _ => strong_subset_weak) (fun _ _ _ => fair_nonempty)

/-- Both routes translate code and assertions identically. -/
theorem toFair_comp (he : M.Equivariant) :
    (toFair (X := X) he .weak).comp (weakToStrong M) = toFair he .strong := rfl

/-- Partial correctness ignores divergence, the only outcome removed. -/
theorem fair_partial_iff (he : M.Equivariant) :
    Plain.PartialCorrectness (scheduled M X m) P σ Q ↔
      Plain.PartialCorrectness (unrestricted M X) P σ Q :=
  ⟨Proofs.reflects_partial he, (toFair he m).mapPartial⟩

/-- Given fair total correctness, this is exactly what remains to prove
for the unrestricted scheduler. It quantifies over every compatible frame. -/
theorem unrestricted_total_iff_of_fair (he : M.Equivariant)
    (ht : Plain.TotalCorrectness (scheduled M X m) P σ Q) :
    Plain.TotalCorrectness (unrestricted M X) P σ Q ↔
      ∀ h ∈ P, ∀ g w, Join h g w → ¬ M.PoolDiverges σ w :=
  ⟨fun hs h hp g w hj => (hs.2 h hp g w hj).2.2, fun hn =>
    total_iff.mpr fun h hp g w hj =>
      fair_of_no_divergence he (hn h hp g w hj) ▸ total_iff.mp ht h hp g w hj⟩

end Silmaril.SSA.HoareTransport
