module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlgRev T}

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

theorem proof_teqAt_of_lawRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → TEqAtRev L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLawRev 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : TEqAtRev L s s' P := by
  have br : ∀ {s s' : CTm T Γ l .reg}, AgreeAtRev s s' P → CValidRegRev L s P → CValidRegRev L s' P →
      TEqAtRev L s s' P := fun h hv hv' => h.teqAt hE hI hW1 hv hv'
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact br (agreeAt_observeRev hW1 e r h1 h2) hv hv'
  | exhaleWeaken e r h1 h2 => exact br (agreeAt_exhaleWeakenRev hW1 e r h1 h2) hv hv'
  | newDiscard r => exact br (agreeAt_newDiscardRev hW1 _) hv hv'
  | inhaleInhale r => exact br (agreeAt_inhaleInhaleRev hI hW1 r) hv hv'
  | exhaleExhale r h1 h2 => exact br (agreeAt_exhaleExhaleRev hE hI hW1 r h1 h2) hv hv'
  | newCommOp r => exact br (agreeAt_newCommOpRev hE hI hW1 hL r) hv hv'
  | newCommInhale r => exact br (agreeAt_newCommInhaleRev hE hI hW1 r) hv hv'
  | newCommExhale r h1 => exact br (agreeAt_newCommExhaleRev hE hI hW1 r h1) hv hv'
  | newCommObserve r h1 => exact br (agreeAt_newCommObserveRev hE hI hW1 r h1) hv hv'
  | newCommNew r => exact br (agreeAt_newCommNewRev hE hI hW1 r) hv hv'
  | inhaleExhale r h1 h2 => exact br (agreeAt_inhaleExhaleRev hW1 hW2 _ h1 h2) hv hv'
  | newInhaleExhale r h1 h2 => exact br (agreeAt_newInhaleExhaleRev hW1 hW2 _ h1 h2) hv hv'
  | newInhale r h1 => exact br (agreeAt_newInhaleRev hW1 r h1) hv hv'
  | havocIdem r h1 => exact br (agreeAt_havocIdemRev hE hI hW1 hW2 r h1) hv hv'
  | havocAbsorb r h1 h2 => exact br (agreeAt_havocAbsorbRev hE hI hW1 hW2 r h1 h2) hv hv'
  | discard r h1 h2 =>
    exact teqAt_discardRev hE hI hW1 hL _ (CEffRegRev.roReg h1.2 (𝓔.has_fx.2 h2)) h1.1 hv hv'
  | duplicate r h1 h2 =>
    exact teqAt_duplicateRev hE hI hW1 hL r (CEffRegRev.roReg h1.2 (𝓔.has_fx.2 h2)) hv hv'
  | commuteRo r h1 h2 h3 h4 =>
    exact teqAt_commuteRoRev hE hI hW1 hL r (CEffRegRev.roReg h1.2 (𝓔.has_fx.2 h2))
      (CEffRegRev.roReg h3.2 (𝓔.has_fx.2 h4)) hv hv'

end Laws

end Ref

end SSA
