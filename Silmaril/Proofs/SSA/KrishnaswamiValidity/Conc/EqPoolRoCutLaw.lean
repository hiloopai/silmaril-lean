module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRoCutLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : Graded.CEffAlg T}

theorem Graded.proof_poolRoLaws : Graded.PoolRoLaws T (EffSemD16.std hE hI hW1 hL) 𝓔 where
  discard r hd hro hv hv' :=
    PoolEqAt9BA.discard hE hI hW1 hL r (CEffReg9BA.roReg hd.2 (𝓔.has_fx.2 hro)) hd.1 hv hv'
  duplicate r hd hro hv hv' :=
    PoolEqAt9BA.duplicate hE hI hW1 hL r (CEffReg9BA.roReg hd.2 (𝓔.has_fx.2 hro)) hv hv'
  commuteRo r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    PoolEqAt9BA.commuteRo hE hI hW1 hL r (CEffReg9BA.roReg hd₁.2 (𝓔.has_fx.2 hro₁))
      (CEffReg9BA.roReg hd₂.2 (𝓔.has_fx.2 hro₂)) hv hv'

theorem Graded.proof_hIn_ofPool {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → PoolEqAt9BA s s' P)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}
    (hl : Graded.CLaw 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : PoolEqAt9BA s s' P := by
  have hRo := Graded.proof_poolRoLaws hE hI hW1 hL (𝓔 := 𝓔)
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact poolEqAt_observe9BA hE hI hW1 hL e r h1 h2 hv hv'
  | observeDiscard Q _ => exact poolEqAt_observeDiscard9BA hE hI hW1 hL Q _ hv hv'
  | discard r h1 h2 => exact hRo.discard _ h1 h2 hv hv'
  | duplicate r h1 h2 => exact hRo.duplicate r h1 h2 hv hv'
  | commuteRo r h1 h2 h3 h4 => exact hRo.commuteRo r h1 h2 h3 h4 hv hv'

end Laws

end Ref

end SSA
