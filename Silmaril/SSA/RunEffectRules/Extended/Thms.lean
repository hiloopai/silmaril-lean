module

public import Silmaril.SSA.RunEffectRules.Acquire.Thms
public import Silmaril.SSA.RunEffectRules.Derivation.Thms
public import Silmaril.SSA.RunEffectRules.Extended.Defs

import Silmaril.Proofs.SSA.RunEffectRules.Extended

/-! Admit thread equations and whole-lock promises recursively in the
premises of Neel Krishnaswami's checked SC rules. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {c : SSA.Ref.CRuleD16} {a : CJudg T 𝓔}

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

theorem extend (d : CheckedOn Sg 𝓔 Ax R a) : ExtendedOn Sg 𝓔 Ax R a :=
  Proofs.extend d

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec
variable (act : 𝓔.ActValid)
include act

/-- The extra rules can occur arbitrarily deep, including under
thread and feedback rules. The original CStep is left intact. -/
theorem sound_extended (d : ExtendedOn Sg 𝓔 Ax R a) : Meaning a :=
  Proofs.sound_extended he hi hw hl h0 spec act d

end SSA.RunEffects.Judgment
