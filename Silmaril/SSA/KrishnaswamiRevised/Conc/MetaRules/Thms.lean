module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem CDerOnRev.typing {R : CRuleRev → Prop} (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    j.IsTy → CDerOnRev Sg 𝓔 Ax (CRuleRev.Typing R) j :=
  CDerOnRev.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem cDer_iff_onRev {j : CJudgRev T 𝓔} : CDerRev Sg 𝓔 Ax j ↔ CDerOnRev Sg 𝓔 Ax (fun _ => True) j :=
  ⟨CDerRev.toOn, CDerOnRev.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem CStepRev.mono {X Y : CJudgRev T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleRev} {j : CJudgRev T 𝓔}
    (h : CStepRev Sg 𝓔 Ax X c j) : CStepRev Sg 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.Ref.CStepRev <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem CDerOnRev.step {R : CRuleRev → Prop} {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    ∃ c, R c ∧ CStepRev Sg 𝓔 Ax (CDerOnRev Sg 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R` whose premises are derivable is derivable. -/
theorem CStepRev.toOn {R : CRuleRev → Prop} {c : CRuleRev} {j : CJudgRev T 𝓔} (hc : R c)
    (h : CStepRev Sg 𝓔 Ax (CDerOnRev Sg 𝓔 Ax R) c j) : CDerOnRev Sg 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Ref.CDerOnRev <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem CDerOnRev.induction_step {R : CRuleRev → Prop} {motive : CJudgRev T 𝓔 → Prop}
    (hstep : ∀ c j, R c → CStepRev Sg 𝓔 Ax (fun j => CDerOnRev Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : motive j :=
  CDerOnRev.proof_induction_step hstep h

end Ref

end SSA
