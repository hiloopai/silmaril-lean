module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CDerOn.proof_typing {R : CRule → Prop} (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    j.IsTy → CDerOn Sg 𝓔 Ax (CRule.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Ref.CDerOn <;> first
          | assumption
          | exact ⟨‹R _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOn.proof_induction_step {R : CRule → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R c → CStep Sg 𝓔 Ax (fun j => CDerOn Sg 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _› ?_
     rule_by_tag SSA.Ref.CStep <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOn Sg 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA
