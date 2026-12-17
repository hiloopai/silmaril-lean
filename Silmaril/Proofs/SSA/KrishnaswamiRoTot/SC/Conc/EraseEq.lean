module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesT3.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EraseEq.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRule → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R) (hE : ∀ b, ¬ R b .eqEffectReg)
  (hE' : ∀ b, ¬ R b .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm.ObsDiscard.proof_follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | mk A Q r₀ =>
      exact ⟨.law (Or.inr rfl) (Ty := fun _ => False) (.observeDiscard Q r') (fun _ h => h.elim)
        hp.withEq (hp.observe_discard hS hI hE hE').withEq, ε, hn.observe_discard hS hI hE hE',
        Fx.le_refl _⟩
  | .lab μ L t M, _ => fun _ t' hr => nomatch hr
  | .eqReg _ _ _ _ _, _ => trivial
  | .eqLab _ _ _ _ _, _ => trivial

end Follows

end SSA.V029ee33c.Ref
