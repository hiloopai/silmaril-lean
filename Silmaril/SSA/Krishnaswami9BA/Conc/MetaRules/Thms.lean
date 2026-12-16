module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem CDerOn9BA.typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) :
    j.IsTy → CDerOn9BA Sg 𝓔 Ax (CRuleD16.Typing R) j :=
  CDerOn9BA.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem cDer_iff_on9BA {j : CJudg9BA T 𝓔} : CDer9BA Sg 𝓔 Ax j ↔ CDerOn9BA Sg 𝓔 Ax (fun _ _ => True) j :=
  ⟨CDer9BA.toOn, CDerOn9BA.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem CStep9BA.mono {X Y : CJudg9BA T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {j : CJudg9BA T 𝓔}
    (h : CStep9BA Sg 𝓔 Ax X c j) : CStep9BA Sg 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.Ref.CStep9BA <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem CDerOn9BA.step {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) :
    ∃ c, R j.flag c ∧ CStep9BA Sg 𝓔 Ax (CDerOn9BA Sg 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R`, at the flag of the conclusion, whose premises are derivable
is derivable. -/
theorem CStep9BA.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {j : CJudg9BA T 𝓔} (hc : R j.flag c)
    (h : CStep9BA Sg 𝓔 Ax (CDerOn9BA Sg 𝓔 Ax R) c j) : CDerOn9BA Sg 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Ref.CDerOn9BA <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem CDerOn9BA.induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg9BA T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep9BA Sg 𝓔 Ax (fun j => CDerOn9BA Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : motive j :=
  CDerOn9BA.proof_induction_step hstep h

end Ref

end SSA
