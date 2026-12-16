module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaRules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **Typing without `eq-effect` does not depend on equality** (theorems.md (S10)): a typing
derived with a set of rules that has no rule `eq-effect` is derived with the rules of typing of the
set.  The only rules with a typing as conclusion and an equation as a premise are the two rules
`eq-effect`. -/
theorem Graded.CDerOn.typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    j.IsTy → Graded.CDerOn Sg 𝓔 Ax (CRuleD16.Typing R) j :=
  Graded.CDerOn.proof_typing hE hE' h

/-- `CDer` is `CDerOn` with every rule. -/
theorem Graded.cDer_iff_on {j : Graded.CJudg T 𝓔} : Graded.CDer Sg 𝓔 Ax j ↔ Graded.CDerOn Sg 𝓔 Ax (fun _ _ => True) j :=
  ⟨Graded.CDer.toOn, Graded.CDerOn.toCDer⟩

/-- One step of a derivation: the premises may be in a larger set. -/
theorem Graded.CStep.mono {X Y : Graded.CJudg T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {j : Graded.CJudg T 𝓔}
    (h : Graded.CStep Sg 𝓔 Ax X c j) : Graded.CStep Sg 𝓔 Ax Y c j := by
  cases h <;> (rule_by_tag SSA.Ref.Graded.CStep <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- A derivable judgement is the conclusion of a rule whose premises are derivable. -/
theorem Graded.CDerOn.step {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    ∃ c, R j.flag c ∧ Graded.CStep Sg 𝓔 Ax (Graded.CDerOn Sg 𝓔 Ax R) c j := by
  cases h <;> exact ⟨_, ‹_›, by constructor <;> assumption⟩

/-- The conclusion of a rule of `R`, at the flag of the conclusion, whose premises are derivable
is derivable. -/
theorem Graded.CStep.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {j : Graded.CJudg T 𝓔} (hc : R j.flag c)
    (h : Graded.CStep Sg 𝓔 Ax (Graded.CDerOn Sg 𝓔 Ax R) c j) : Graded.CDerOn Sg 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Ref.Graded.CDerOn <;> assumption)

/-- Induction on a derivation, with one case for all the rules: a property holds of the
derivable judgements when it holds of the conclusion of every rule whose premises are derivable
and have it. -/
theorem Graded.CDerOn.induction_step {R : Bool → CRuleD16 → Prop} {motive : Graded.CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      Graded.CStep Sg 𝓔 Ax (fun j => Graded.CDerOn Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : motive j :=
  Graded.CDerOn.proof_induction_step hstep h

end Ref

end SSA
