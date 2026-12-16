module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CDerOn9BA.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) :
    j.IsTy → CDerOn9BA Sg 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Ref.CDerOn9BA <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOn9BA.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg9BA T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep9BA Sg 𝓔 Ax (fun j => CDerOn9BA Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _ _› ?_
     rule_by_tag SSA.Ref.CStep9BA <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOn9BA Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA
