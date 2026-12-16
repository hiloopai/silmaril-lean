module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

theorem CDerOnRev.proof_typing {R : CRuleRev → Prop} (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    j.IsTy → CDerOnRev Sg 𝓔 Ax (CRuleRev.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Ref.CDerOnRev <;> first
          | assumption
          | exact ⟨‹R _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOnRev.proof_induction_step {R : CRuleRev → Prop} {motive : CJudgRev T 𝓔 → Prop}
    (hstep : ∀ c j, R c → CStepRev Sg 𝓔 Ax (fun j => CDerOnRev Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _› ?_
     rule_by_tag SSA.Ref.CStepRev <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOnRev Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA
