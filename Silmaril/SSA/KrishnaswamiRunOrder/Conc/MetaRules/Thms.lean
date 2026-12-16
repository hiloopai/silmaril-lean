module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem CDerOn.typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    j.IsTy → CDerOn Sg 𝓔 Ax (CRuleD16.Typing R) j :=
  CDerOn.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem cDer_iff_on {j : CJudg T 𝓔} : CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax (fun _ _ => True) j :=
  ⟨CDer.toOn, CDerOn.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem CStep.mono {X Y : CJudg T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {j : CJudg T 𝓔}
    (h : CStep Sg 𝓔 Ax X c j) : CStep Sg 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.RunOrder.Ref.CStep <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem CDerOn.step {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    ∃ c, R j.flag c ∧ CStep Sg 𝓔 Ax (CDerOn Sg 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R`, at the flag of the conclusion, whose premises are derivable
is derivable. -/
theorem CStep.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {j : CJudg T 𝓔} (hc : R j.flag c)
    (h : CStep Sg 𝓔 Ax (CDerOn Sg 𝓔 Ax R) c j) : CDerOn Sg 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.RunOrder.Ref.CDerOn <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem CDerOn.induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep Sg 𝓔 Ax (fun j => CDerOn Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : motive j :=
  CDerOn.proof_induction_step hstep h

end Ref

end SSA.RunOrder
