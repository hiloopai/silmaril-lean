module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCutLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlgD16 T}

theorem proof_poolRoLawsD16 : PoolRoLawsD16 T (EffSemD16.std hE hI hW1 hL) 𝓔 where
  discard r hd hro hv hv' :=
    PoolEqAtD16.discard hE hI hW1 hL r (CEffRegD16.roReg hd.2 (𝓔.has_fx.2 hro)) hd.1 hv hv'
  duplicate r hd hro hv hv' :=
    PoolEqAtD16.duplicate hE hI hW1 hL r (CEffRegD16.roReg hd.2 (𝓔.has_fx.2 hro)) hv hv'
  commuteRo r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    PoolEqAtD16.commuteRo hE hI hW1 hL r (CEffRegD16.roReg hd₁.2 (𝓔.has_fx.2 hro₁))
      (CEffRegD16.roReg hd₂.2 (𝓔.has_fx.2 hro₂)) hv hv'

theorem proof_hIn_ofPoolD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → PoolEqAtD16 s s' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hl : CLawD16 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : PoolEqAtD16 s s' P := by
  have hRo := proof_poolRoLawsD16 hE hI hW1 hL (𝓔 := 𝓔)
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact poolEqAt_observeD16 hE hI hW1 hL e r h1 h2 hv hv'
  | observeDiscard Q _ => exact poolEqAt_observeDiscard hE hI hW1 hL Q _ hv hv'
  | discard r h1 h2 => exact hRo.discard _ h1 h2 hv hv'
  | duplicate r h1 h2 => exact hRo.duplicate r h1 h2 hv hv'
  | commuteRo r h1 h2 h3 h4 => exact hRo.commuteRo r h1 h2 h3 h4 hv hv'

end Laws

end Ref

end SSA
