module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CDerOn.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    j.IsTy → Graded.CDerOn Sg 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Ref.Graded.CDerOn <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem Graded.CDerOn.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : Graded.CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      Graded.CStep Sg 𝓔 Ax (fun j => Graded.CDerOn Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _ _› ?_
     rule_by_tag SSA.Ref.Graded.CStep <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → Graded.CDerOn Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA
