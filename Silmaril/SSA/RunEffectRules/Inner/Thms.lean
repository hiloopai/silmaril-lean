module

public import Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms
public import Silmaril.SSA.RunEffectRules.Derivation.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Inner

/-! For Krishnaswami's frozen syntax, primitive axioms sound at a type
suffice for all typings and all inner equations. The proof uses his
CDerOn.valid_of as in CDerOn.safe_any, and the one-way segment bridge. -/

public section

namespace SSA.RunEffects.Judgment

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T 𝓔}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (act : 𝓔.ActValid)
  (primitive : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
    Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
include he hi hw hl h0 spec act primitive

/-- No rule exclusions or determinacy composition hypotheses.
This implication uses derivability in the frozen syntax. -/
theorem sound_inner (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) (inner : j.flag = false) : Meaning j :=
  Proofs.sound_inner he hi hw hl h0 spec act primitive d inner

/-- In the frozen syntax only three kinds of outer equation need
an additional check once the inner laws hold at a type. -/
theorem sound_of_inner
    (outer : ∀ c a, c = .law ∨ c = .det ∨ c = .fixUnif → a.flag = true → R true c →
      RunOrder.Ref.CStep Sg.lift 𝓔 Ax (RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R) c a → Guard c a)
    (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) : Meaning j :=
  Proofs.sound_of_inner he hi hw hl h0 spec act primitive outer d

end SSA.RunEffects.Judgment
