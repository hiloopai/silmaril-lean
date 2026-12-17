module

public import Silmaril.SSA.RunEffects.Bounds.Defs
public import Silmaril.SSA.Refinement.BaseProgress.Thms

/-! Classifying the two read-only bounds of decision 71 in Neel Krishnaswami's *ssa-v2*. -/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

namespace Proofs

theorem ro_det (h : Ro M sem Sp D c p) : Det M sem Sp D c p := by
  rcases h with ⟨x,h⟩ | h
  · have le : LeR M sem Sp D c (Tree.thrF (Tree.ret x)) p := by rwa [Tree.thrF_ret]
    exact ⟨Tree.ret x, DeterministicPools.supports_base le.valid'.sup, M.psiDet_ret D x p.1, le⟩
  · have le : LeR M sem Sp D c (Tree.thrF (⊥ : Tree S.R X)) p := by rwa [Tree.thrF_bot]
    refine ⟨⊥, DeterministicPools.supports_base le.valid'.sup, ?_, le⟩
    intro _ _ _ w _
    refine ⟨M.not_faults_bot, Or.inl ⟨M.diverges_bot, ?_⟩⟩
    rintro _ ⟨_, _, _, hex, _⟩
    exact M.not_exits_bot hex

end Proofs
end SSA.RunEffects
