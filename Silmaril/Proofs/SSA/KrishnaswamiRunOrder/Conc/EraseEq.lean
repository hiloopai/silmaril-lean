module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.Erase.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesT3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

open _root_.SSA.RunOrder.Ref

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm.ObsDiscard.proof_follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | mk A Q r₀ =>
      exact ⟨.law (Ty := fun _ => False) (.observeDiscard Q r') (fun _ h => h.elim) hp.toCDer
        (hp.observe_discard hS hI hE hE').toCDer, ε, hn.observe_discard hS hI hE hE',
        Fx.le_refl _⟩
  | .lab μ L t M, _ => fun _ t' hr => nomatch hr
  | .eqReg _ _ _ _ _, _ => trivial
  | .eqLab _ _ _ _ _, _ => trivial

end Follows

end Ref

end SSA.RunOrder
