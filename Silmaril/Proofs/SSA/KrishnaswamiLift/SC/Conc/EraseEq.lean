module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseEq.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EraseEq.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

Silmaril replays the author's observe-discard argument using the revised
rule set for the body and the equation.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem Proofs.obsDiscard_follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | mk A Q r₀ =>
      exact ⟨.law (Ty := fun _ => False) (.observeDiscard Q r') (fun _ h => h.elim) hp.toCDer
        (CDerOn.observe_discard hS hI hE hE' hp).toCDer, ε, CDerOn.observe_discard hS hI hE hE' hn,
        Fx.le_refl _⟩
  | .lab μ L t M, _ => fun _ t' hr => nomatch hr
  | .eqReg _ _ _ _ _, _ => trivial
  | .eqLab _ _ _ _ _, _ => trivial

end Follows

end Ref

end SSA.V2cf150ea
