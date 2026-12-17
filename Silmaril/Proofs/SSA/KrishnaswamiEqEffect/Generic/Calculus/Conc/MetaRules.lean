module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRules.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.

-/

public section

namespace SSA.Va743ddf4.Ref

open SSA.Designated SSA.Designated.Ref
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    j.IsTy → CDerOn 𝒪 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc (hE _)
  | eqEffectLab hc => exact absurd hc (hE' _)
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOn.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c b j, R b c →
      CStep 𝒪 𝓔 Ax (fun j => CDerOn 𝒪 𝓔 Ax R j ∧ motive j) c b j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ _ ‹R _ _› ?_
     rule_by_tag SSA.Va743ddf4.Ref.CStep <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOn 𝒪 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end SSA.Va743ddf4.Ref
