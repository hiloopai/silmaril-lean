module

public import Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms
public import Silmaril.SSA.RunEffectRules.Derivation.Thms

/-! For Krishnaswami's frozen syntax, primitive axioms sound at a type
suffice for all typings and all inner equations. The proof uses his
CDerOn.valid_of as in CDerOn.safe_any, and the one-way segment bridge. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T 𝓔}

private theorem outer_guard {c : SSA.Ref.CRuleD16} (outer : j.flag = true)
    (other : c = .law ∨ c = .det ∨ c = .fixUnif → Guard c j) : Guard c j := by
  cases c <;> try exact trivial
  case law => exact other (.inl rfl)
  case det => exact other (.inr (.inl rfl))
  case fixUnif => exact other (.inr (.inr rfl))
  all_goals cases j <;> first | exact trivial | cases outer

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
theorem sound_inner (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) (inner : j.flag = false) : Meaning j := by
  have v := RunOrder.Ref.CDerOn.valid_of he hi hw hl spec (EffGens.std he hi hw hl spec 𝓔 act)
    (EqSem.ofTEq T he hi hw) (fun _ => RunOrder.Ref.sat_ofTEq_inner he hi hw hl primitive)
    (fun _ => keepsEff_ofTEq he hi hw hl) (fun _ => EqSem.ofTEq_detSound he hi hw hl)
    (fun _ => EqSem.ofTEq_unif he hi hw)
    (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif he hi hw)) d
  cases j with
  | reg μ L r P ε => exact Reserved.Typed.of_segments (j := .reg μ L r P ε) h0 trivial v
  | lab μ L t N => exact Reserved.Typed.of_segments (𝓔 := 𝓔) (j := .lab μ L t N) h0 trivial v
  | eqReg b L r r' P =>
    cases inner
    exact PoolRelRuns.Reg.of_poolR
      (RunOrder.Ref.CDerOn.eq_sound_poolR_inner he hi hw h0 hl spec act primitive (j := .reg L r r' P) d)
  | eqLab b L t t' N =>
    cases inner
    exact PoolRelRuns.Lab.of_poolR
      (RunOrder.Ref.CDerOn.eq_sound_poolR_inner he hi hw h0 hl spec act primitive (j := .lab L t t' N) d)

/-- In the frozen syntax only three kinds of outer equation need
an additional check once the inner laws hold at a type. -/
theorem sound_of_inner
    (outer : ∀ c a, c = .law ∨ c = .det ∨ c = .fixUnif → a.flag = true → R true c →
      RunOrder.Ref.CStep Sg.lift 𝓔 Ax (RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R) c a → Guard c a)
    (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) : Meaning j := by
  refine RunOrder.Ref.CDerOn.induction_step (motive := Meaning) ?_ d
  intro c a ok step
  have sub := step.mono fun _ x => x.1
  cases b : a.flag with
  | false => exact sound_inner he hi hw hl h0 spec act primitive (sub.toOn ok) b
  | true =>
    exact sound_step he hi hw hl h0 spec act step
      (outer_guard b (fun kind => outer c a kind b (b ▸ ok) sub)) fun _ x => x.2

end SSA.RunEffects.Judgment.Proofs
