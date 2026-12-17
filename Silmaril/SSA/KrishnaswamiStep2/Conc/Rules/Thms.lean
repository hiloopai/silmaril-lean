module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open _root_.SSA.Specified.Ref (OpSpecs)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- A law with more typings given. -/
theorem CLaw.mono {𝓔 : CEffAlg T} {Ax : CAx T} {Ty Ty' : CJudg T 𝓔 → Prop}
    (hT : ∀ j, Ty j → Ty' j) {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CLaw 𝓔 Ax Ty b L r r' P) :
    CLaw 𝓔 Ax Ty' b L r r' P := by
  cases h <;> (rule_by_tag SSA.Vff77e904.Ref.CLaw <;> first | assumption | exact hT _ ‹_›)

/-- A law that is not a law of threads is a law. -/
theorem CLaw.thr {𝓔 : CEffAlg T} {Ax : CAx T} {Ty : CJudg T 𝓔 → Prop} {Γ : Ctx S} {ξ : Comp Γ}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty false L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases h <;> (rule_by_tag SSA.Vff77e904.Ref.CLaw <;> assumption)

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDer.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw 𝓔 Ax (CDer 𝒪 𝓔 Ax) b L r r' P) (d : CDer 𝒪 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer 𝒪 𝓔 Ax (.reg .part L r' P ε')) : CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLaw.toTrue {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty b L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- An equation derived without a law of threads is derived. -/
theorem CDer.thr {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) : CDer 𝒪 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Vff77e904.Ref.CDer <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEq.thr {j : CEqJ T} (h : CEq 𝒪 𝓔 Ax false j) : CEq 𝒪 𝓔 Ax true j := by
  cases j <;> exact CDer.thr h

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem CDerOn.typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    j.IsTy → CDerOn 𝒪 𝓔 Ax (CRuleD16.Typing R) j :=
  CDerOn.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem cDer_iff_on {j : CJudg T 𝓔} : CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax (fun _ _ => True) j :=
  ⟨CDer.toOn, CDerOn.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem CStep.mono {X Y : CJudg T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {j : CJudg T 𝓔}
    (h : CStep 𝒪 𝓔 Ax X c j) : CStep 𝒪 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.Vff77e904.Ref.CStep <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem CDerOn.step {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    ∃ c, R j.flag c ∧ CStep 𝒪 𝓔 Ax (CDerOn 𝒪 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R`, at the flag of the conclusion, whose premises are derivable
is derivable. -/
theorem CStep.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {j : CJudg T 𝓔} (hc : R j.flag c)
    (h : CStep 𝒪 𝓔 Ax (CDerOn 𝒪 𝓔 Ax R) c j) : CDerOn 𝒪 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Vff77e904.Ref.CDerOn <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem CDerOn.induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep 𝒪 𝓔 Ax (fun j => CDerOn 𝒪 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : motive j :=
  CDerOn.proof_induction_step hstep h

end Ref

end SSA.Vff77e904
