module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  {𝓔 : CEffAlg T}

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hLP hW2

theorem proof_teqAt_of_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P := by
  have br : ∀ {s s' : CTm T Γ l .reg}, AgreeAt s s' P → CValidReg L s P → CValidReg L s' P →
      TEqAt L s s' P := fun h hv hv' => h.teqAt hE hI hW1 hLP hv hv'
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact br (agreeAt_observe hW1 e r h1 h2) hv hv'
  | exhaleWeaken e r h1 h2 => exact br (agreeAt_exhaleWeaken hW1 e r h1 h2) hv hv'
  | newDiscard r => exact br (agreeAt_newDiscard hW1 _) hv hv'
  | inhaleInhale r => exact br (agreeAt_inhaleInhale hI hW1 r) hv hv'
  | exhaleExhale r h1 h2 => exact br (agreeAt_exhaleExhale hE hI hW1 r h1 h2) hv hv'
  | newCommOp r => exact br (agreeAt_newCommOp hE hI hW1 hL r) hv hv'
  | newCommInhale r => exact br (agreeAt_newCommInhale hE hI hW1 r) hv hv'
  | newCommExhale r h1 => exact br (agreeAt_newCommExhale hE hI hW1 r h1) hv hv'
  | newCommObserve r h1 => exact br (agreeAt_newCommObserve hE hI hW1 r h1) hv hv'
  | newCommNew r => exact br (agreeAt_newCommNew hE hI hW1 r) hv hv'
  | inhaleExhale r h1 h2 => exact br (agreeAt_inhaleExhale hW1 hW2 _ h1 h2) hv hv'
  | newInhaleExhale r h1 h2 => exact br (agreeAt_newInhaleExhale hW1 hW2 _ h1 h2) hv hv'
  | newInhale r h1 => exact br (agreeAt_newInhale hW1 r h1) hv hv'
  | havocIdem r h1 => exact br (agreeAt_havocIdem hE hI hW1 hW2 r h1) hv hv'
  | havocAbsorb r h1 h2 => exact br (agreeAt_havocAbsorb hE hI hW1 hW2 r h1 h2) hv hv'
  | discard r h1 h2 =>
    exact teqAt_discard hE hI hW1 hLP hL _ (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2)) h1.1 hv hv'
  | duplicate r h1 h2 =>
    exact teqAt_duplicate hE hI hW1 hLP hL r (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2)) hv hv'
  | commuteRo r h1 h2 h3 h4 =>
    exact teqAt_commuteRo hE hI hW1 hLP hL r (CEffReg.roReg h1.2 (𝓔.has_fx.2 h2))
      (CEffReg.roReg h3.2 (𝓔.has_fx.2 h4)) hv hv'

end Laws

end Ref

end SSA
