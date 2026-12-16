module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Closed

/-!
SC scheduler states. We reuse Neel Krishnaswami's state relation and update
lemmas from the RA comparison. Freshness in the reverse direction concerns
the actual names made by the step.
-/

public section

namespace SSA.SignatureRestriction

open Nom Machine
open RAV (PRelab)

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 U W}
  {σ σ' : St 𝔸 S X} {τ τ' : St 𝔸 U X} {w w' : W} {B : Finset 𝔸}

theorem closed_step (h : PRelab f hf σ τ) (hs : (M.restrict f).PoolStep σ w B σ' w') :
    ∃ τ', M.PoolStep τ w B τ' w' ∧ PRelab f hf σ' τ' :=
  Proofs.closed_step h hs

/-- Necessary and sufficient to lift this very step with the same new names. -/
theorem closed_step_back_iff (h : PRelab f hf σ τ) (hs : M.PoolStep τ w B τ' w') :
    (∃ σ', (M.restrict f).PoolStep σ w B σ' w' ∧ PRelab f hf σ' τ') ↔
      Disjoint B (supp σ) :=
  Proofs.closed_step_back_iff h hs

theorem closed_fault (h : PRelab f hf σ τ) : (M.restrict f).PoolFault σ w ↔ M.PoolFault τ w :=
  Proofs.closed_fault h

theorem closed_stuck (h : PRelab f hf σ τ) : (M.restrict f).PoolStuck σ w ↔ M.PoolStuck τ w :=
  Proofs.closed_stuck h

end SSA.SignatureRestriction
