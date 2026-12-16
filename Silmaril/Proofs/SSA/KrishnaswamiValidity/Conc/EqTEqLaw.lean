module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : Graded.CEffAlg T}

theorem Graded.proof_teqAt_of_law {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hl : Graded.CLaw 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : TEqAt9BA L s s' P := by
  have br : ∀ {s s' : CTm9BA T Γ ξ l .reg}, AgreeAt9BA s s' P → CValidReg9BA L s P → CValidReg9BA L s' P →
      TEqAt9BA L s s' P := fun h hv hv' => h.teqAt hE hI hW1 hv hv'
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact br (agreeAt_observe9BA hW1 e r h1 h2) hv hv'
  | observeDiscard Q _ => exact br (agreeAt_observeDiscard9BA hW1 Q _) hv hv'
  | discard r h1 h2 =>
    exact teqAt_discard9BA hE hI hW1 hL _ (CEffReg9BA.roReg h1.2 (𝓔.has_fx.2 h2)) h1.1 hv hv'
  | duplicate r h1 h2 =>
    exact teqAt_duplicate9BA hE hI hW1 hL r (CEffReg9BA.roReg h1.2 (𝓔.has_fx.2 h2)) hv hv'
  | commuteRo r h1 h2 h3 h4 =>
    exact teqAt_commuteRo9BA hE hI hW1 hL r (CEffReg9BA.roReg h1.2 (𝓔.has_fx.2 h2))
      (CEffReg9BA.roReg h3.2 (𝓔.has_fx.2 h4)) hv hv'

end Laws

end Ref

end SSA
