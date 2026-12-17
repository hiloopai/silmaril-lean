module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqLaw.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlg T}

theorem proof_teqAt_of_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P := by
  have br : ∀ {s s' : CTm T Γ ξ l .reg}, AgreeAt s s' P → CValidReg L s P → CValidReg L s' P →
      TEqAt L s s' P := fun h hv hv' => h.teqAt hE hI hW1 hv hv'
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact br (agreeAt_observe hW1 e r h1 h2) hv hv'
  | observeDiscard Q _ => exact br (agreeAt_observeDiscard hW1 Q _) hv hv'
  | discard r h1 h2 =>
    exact teqAt_discard hE hI hW1 hL _ (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2)) h1.1 hv hv'
  | duplicate r h1 h2 =>
    exact teqAt_duplicate hE hI hW1 hL r (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2)) hv hv'
  | commuteRo r h1 h2 h3 h4 =>
    exact teqAt_commuteRo hE hI hW1 hL r (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2))
      (CEffReg.roReg h3.2 (𝓔.has_fx.2 h4)) hv hv'

end Laws

end Ref

end SSA.RunOrder
