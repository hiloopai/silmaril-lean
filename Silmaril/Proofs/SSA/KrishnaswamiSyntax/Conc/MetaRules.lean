module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

open Lean Meta Elab Command

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CDerOn.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    j.IsTy → CDerOn Sg 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Interpreted.Ref.CDerOn <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOn.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep Sg 𝓔 Ax (fun j => CDerOn Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _ _› ?_
     rule_by_tag SSA.Interpreted.Ref.CStep <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOn Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA.Interpreted
