module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem CDerOnD16.typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    j.IsTy → CDerOnD16 Sg 𝓔 Ax (CRuleD16.Typing R) j :=
  CDerOnD16.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem cDer_iff_onD16 {j : CJudgD16 T 𝓔} : CDerD16 Sg 𝓔 Ax j ↔ CDerOnD16 Sg 𝓔 Ax (fun _ _ => True) j :=
  ⟨CDerD16.toOn, CDerOnD16.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem CStepD16.mono {X Y : CJudgD16 T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {j : CJudgD16 T 𝓔}
    (h : CStepD16 Sg 𝓔 Ax X c j) : CStepD16 Sg 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.Ref.CStepD16 <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem CDerOnD16.step {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    ∃ c, R j.flag c ∧ CStepD16 Sg 𝓔 Ax (CDerOnD16 Sg 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R`, at the flag of the conclusion, whose premises are derivable
is derivable. -/
theorem CStepD16.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {j : CJudgD16 T 𝓔} (hc : R j.flag c)
    (h : CStepD16 Sg 𝓔 Ax (CDerOnD16 Sg 𝓔 Ax R) c j) : CDerOnD16 Sg 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Ref.CDerOnD16 <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem CDerOnD16.induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudgD16 T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStepD16 Sg 𝓔 Ax (fun j => CDerOnD16 Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : motive j :=
  CDerOnD16.proof_induction_step hstep h

end Ref

end SSA
