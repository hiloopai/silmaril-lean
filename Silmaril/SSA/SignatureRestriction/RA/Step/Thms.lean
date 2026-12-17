module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Step

/-! Reverse a step of Neel Krishnaswami's scheduler with views after a contraction. -/

public section

namespace SSA.SignatureRestriction.Viewed

open Nom Machine RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 (U.withView 𝔸) W}
  {σ : St 𝔸 S X} {τ : St 𝔸 U X} {w w' : W} {𝒱 : Views 𝔸} {B : Finset 𝔸}

/-- Exact back step with unchanged views, memory and newly allocated atoms. -/
theorem step_back_iff (h : PRelab f hf σ τ) {d : St 𝔸 U X × Views 𝔸}
    (hs : RPoolStep M (τ, 𝒱) w B d w') :
    (∃ σ', RPoolStep (M.restrict f.withView) (σ, 𝒱) w B (σ', d.2) w' ∧
      PRelab f hf σ' d.1) ↔ Disjoint B (supp σ) :=
  Proofs.step_back_iff h hs

end SSA.SignatureRestriction.Viewed
