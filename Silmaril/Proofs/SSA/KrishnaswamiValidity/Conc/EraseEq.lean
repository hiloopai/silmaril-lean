module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolHolesT3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace Ref

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm9BA.ObsDiscard.proof_followsGraded :
    ∀ j : Graded.CJudg T 𝓔, Graded.CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν CTm9BA.ObsDiscard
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

end SSA
