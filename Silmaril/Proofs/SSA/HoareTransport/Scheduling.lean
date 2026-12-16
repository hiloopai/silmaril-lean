module

public import Silmaril.SSA.HoareTransport.Coverage

public section

namespace Silmaril.SSA.HoareTransport.Proofs

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed Logic.Hoare.Transport

universe u

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {σ : St A S X} {w : W} {m : FairPools.Mode}
  {P : Set W} {Q : Set (X × W)}

open FairPools

private theorem reaches {c d : St A S X × W} {l B} (h : History M c l B d) :
    M.PoolReaches c.1 c.2 d.1 d.2 := by
  induction h with
  | nil => exact .refl _ _
  | cons hs _ ih => exact .step (poolStep_iff.mpr ⟨_, hs⟩) ih

/-- Extend the empty schedule to a finite observation or a strongly
fair path. A turn at bottom contributes divergence in either policy. -/
theorem fair_nonempty : (fair M m σ w).Nonempty := by
  rcases (History.nil (M := M) (σ, w)).extend with ⟨l, B, ⟨τ, v⟩, hh, hs⟩ | ⟨p, a, hp, hf, _⟩
  · rcases hs with ⟨x, hd⟩ | hf | hb | ⟨i, hi⟩
    · exact ⟨.exit _, B, x, v, ⟨l, τ, hh, hh.allowed m, hd⟩, rfl⟩
    · exact ⟨.fault, faults_iff.mpr ⟨τ, v, reaches hh, hf⟩⟩
    · exact ⟨.deadlock, fairBlocked_iff.mpr ⟨τ, v, reaches hh, hb⟩⟩
    · exact ⟨.diverge, diverges_iff.mpr (.inl ⟨τ, v, i, reaches hh, hi⟩)⟩
  · refine ⟨.diverge, diverges_iff.mpr (.inr ⟨p, a, hp, ?_⟩)⟩
    cases m
    · exact Strong.weak hf.fair
    · exact hf.fair

theorem strong_subset_weak : fair M .strong σ w ⊆ fair M .weak σ w := by
  rintro (r | _ | _ | _) h
  · obtain ⟨B, x, v, hs, e⟩ := h
    exact ⟨B, x, v, exits_iff.mpr (exits_iff.mp hs), e⟩
  · rcases diverges_iff.mp h with h | ⟨p, a, hp, hf⟩
    · exact diverges_iff.mpr (.inl h)
    · exact diverges_iff.mpr (.inr ⟨p, a, hp, Strong.weak hf⟩)
  · exact fairBlocked_iff.mpr (fairBlocked_iff.mp h)
  · exact faults_iff.mpr (faults_iff.mp h)

theorem reflects_partial (he : M.Equivariant)
    (ht : Plain.PartialCorrectness (scheduled M X m) P σ Q) :
    Plain.PartialCorrectness (unrestricted M X) P σ Q := by
  intro h hp g w hj a ha
  by_cases hd : a = .diverge
  · exact Or.inr (Or.inl hd)
  apply ht h hp g w hj
  rw [fair_eq he]
  exact ⟨ha, fun eq => (hd eq).elim⟩

end Silmaril.SSA.HoareTransport.Proofs
