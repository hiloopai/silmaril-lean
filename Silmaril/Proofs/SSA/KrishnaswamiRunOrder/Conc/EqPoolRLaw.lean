module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRoCutLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRLaw.lean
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
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

variable {𝓔 : CEffAlg T}

include hnb

theorem proof_hIn_ofPoolR {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P := by
  have hRo := poolRoLawsR hE hI hW1 hnb hL (𝓔 := 𝓔)
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact poolEqAtR_observe hE hI hW1 hnb hL e r h1 h2 hv hv'
  | observeDiscard Q _ => exact poolEqAtR_observeDiscard hE hI hW1 hnb hL Q _ hv hv'
  | discard r h1 h2 => exact hRo.discard _ h1 h2 hv hv'
  | duplicate r h1 h2 => exact hRo.duplicate r h1 h2 hv hv'
  | commuteRo r h1 h2 h3 h4 => exact hRo.commuteRo r h1 h2 h3 h4 hv hv'

end Laws

end Ref

end SSA.RunOrder
