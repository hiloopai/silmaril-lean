module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlgD16 T}

theorem proof_teqAt_of_lawD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)
    {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hl : CLawD16 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : TEqAtD16 L s s' P := by
  have br : ∀ {s s' : CTmD16 T Γ l .reg}, AgreeAtD16 s s' P → CValidRegD16 L s P → CValidRegD16 L s' P →
      TEqAtD16 L s s' P := fun h hv hv' => h.teqAt hE hI hW1 hv hv'
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact br (agreeAt_observeD16 hW1 e r h1 h2) hv hv'
  | observeDiscard Q _ => exact br (agreeAt_observeDiscard hW1 Q _) hv hv'
  | discard r h1 h2 =>
    exact teqAt_discardD16 hE hI hW1 hL _ (CEffRegD16.roReg h1.2 (𝓔.has_fx.2 h2)) h1.1 hv hv'
  | duplicate r h1 h2 =>
    exact teqAt_duplicateD16 hE hI hW1 hL r (CEffRegD16.roReg h1.2 (𝓔.has_fx.2 h2)) hv hv'
  | commuteRo r h1 h2 h3 h4 =>
    exact teqAt_commuteRoD16 hE hI hW1 hL r (CEffRegD16.roReg h1.2 (𝓔.has_fx.2 h2))
      (CEffRegD16.roReg h3.2 (𝓔.has_fx.2 h4)) hv hv'

end Laws

end Ref

end SSA
