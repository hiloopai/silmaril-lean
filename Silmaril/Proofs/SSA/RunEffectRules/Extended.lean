module

public import Silmaril.SSA.RunEffectRules.Acquire.Thms
public import Silmaril.SSA.RunEffectRules.Derivation.Thms
public import Silmaril.SSA.RunEffectRules.Extended.Defs

/-! Admit thread equations and whole-lock promises recursively in the
premises of Neel Krishnaswami's checked SC rules. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {c : SSA.Ref.CRuleD16} {a : CJudg T 𝓔}

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

theorem extend (d : CheckedOn Sg 𝓔 Ax R a) : ExtendedOn Sg 𝓔 Ax R a := by
  induction d with
  | node ok check step _ ih => exact .node ok check step ih

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec
variable (act : 𝓔.ActValid)
include act

/-- The extra rules can occur arbitrarily deep, including under
thread and feedback rules. The original CStep is left intact. -/
theorem sound_extended (d : ExtendedOn Sg 𝓔 Ax R a) : Meaning a := by
  induction d with
  | node _ check step _ ih => exact sound_step he hi hw hl h0 spec act step check ih
  | subReg _ _ _ eq donor => exact (reg_iff hw eq).mpr donor
  | subLab _ _ _ eq donor => exact (lab_iff hw eq).mpr donor
  | eqEffectReg _ _ _ _ src eq donor =>
    exact ⟨src.1, (effReg_iff hw eq).mpr donor.2⟩
  | eqEffectLab _ _ same _ _ src eq donor =>
    exact ⟨SafeRel.ValidLab.sub src.1 fun γ e => (LTyR.at_eq_of_set_eq same γ e).superset,
      (effLab_iff hw eq).mpr donor.2⟩
  | @acquire1 Γ ξ l μ _ _ _ _ _ _ _ _ _ _ level _ le ih =>
    have e := Judgment.acquire1 he hi hw hl (Reserved.CEffReg.author_iff.mp ih.2)
    refine ⟨?_, Reserved.CEffReg.author_iff.mpr (e.subEff le)⟩
    let safe := (scRunsSafety (T := T) he hi hw hl spec).rel μ
    cases μ <;> exact SafeRel.ValidReg.acquire safe.acquire level ih.1

end SSA.RunEffects.Judgment.Proofs
