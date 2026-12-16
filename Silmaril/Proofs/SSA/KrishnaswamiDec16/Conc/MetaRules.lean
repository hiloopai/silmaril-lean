module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CDerOnD16.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    j.IsTy → CDerOnD16 Sg 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Ref.CDerOnD16 <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOnD16.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudgD16 T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStepD16 Sg 𝓔 Ax (fun j => CDerOnD16 Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _ _› ?_
     rule_by_tag SSA.Ref.CStepD16 <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOnD16 Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA
