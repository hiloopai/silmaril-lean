module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlgRev T}

theorem proof_poolRoLawsRev : PoolRoLawsRev T (EffSem.std hE hI hW1 hL) 𝓔 where
  discard r hd hro hv hv' :=
    PoolEqAt.discardRev hE hI hW1 hL r (CEffRegRev.roReg hd.2 (𝓔.has_fx.2 hro)) hd.1 hv hv'
  duplicate r hd hro hv hv' :=
    PoolEqAt.duplicateRev hE hI hW1 hL r (CEffRegRev.roReg hd.2 (𝓔.has_fx.2 hro)) hv hv'
  commuteRo r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    PoolEqAt.commuteRoRev hE hI hW1 hL r (CEffRegRev.roReg hd₁.2 (𝓔.has_fx.2 hro₁))
      (CEffRegRev.roReg hd₂.2 (𝓔.has_fx.2 hro₂)) hv hv'

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

theorem proof_hIn_ofPoolRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → PoolEqAt s s' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLawRev 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : PoolEqAt s s' P := by
  have hRo := proof_poolRoLawsRev hE hI hW1 hL (𝓔 := 𝓔)
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact poolEqAt_observeRev hE hI hW1 hL e r h1 h2 hv hv'
  | exhaleWeaken e r h1 h2 => exact poolEqAt_exhaleWeakenRev hE hI hW1 hL e r h1 h2 hv hv'
  | newDiscard r => exact poolEqAt_newDiscardRev hE hI hW1 hL _ hv hv'
  | inhaleInhale r => exact poolEqAt_inhaleInhaleRev hE hI hW1 hL r hv hv'
  | exhaleExhale r h1 h2 => exact poolEqAt_exhaleExhaleRev hE hI hW1 hL r h1 h2 hv hv'
  | newCommOp r => exact poolEqAt_newCommOpRev hE hI hW1 hL r hv hv'
  | newCommInhale r => exact poolEqAt_newCommInhaleRev hE hI hW1 hL r hv hv'
  | newCommExhale r h1 => exact poolEqAt_newCommExhaleRev hE hI hW1 hL r h1 hv hv'
  | newCommObserve r h1 => exact poolEqAt_newCommObserveRev hE hI hW1 hL r h1 hv hv'
  | newCommNew r => exact poolEqAt_newCommNewRev hE hI hW1 hL r hv hv'
  | inhaleExhale r h1 h2 => exact poolEqAt_inhaleExhaleRev hE hI hW1 hL hW2 _ h1 h2 hv hv'
  | newInhaleExhale r h1 h2 =>
    exact poolEqAt_newInhaleExhaleRev hE hI hW1 hL hW2 _ h1 h2 hv hv'
  | newInhale r h1 => exact poolEqAt_newInhaleRev hE hI hW1 hL r h1 hv hv'
  | havocIdem r h1 => exact poolEqAt_havocIdemRev hE hI hW1 hL hW2 r h1 hv hv'
  | havocAbsorb r h1 h2 => exact poolEqAt_havocAbsorbRev hE hI hW1 hL hW2 r h1 h2 hv hv'
  | discard r h1 h2 => exact hRo.discard _ h1 h2 hv hv'
  | duplicate r h1 h2 => exact hRo.duplicate r h1 h2 hv hv'
  | commuteRo r h1 h2 h3 h4 => exact hRo.commuteRo r h1 h2 h3 h4 hv hv'

end Laws

end Ref

end SSA
