module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRules.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open _root_.SSA.Specified.Ref (OpSpecs)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_typing {R : Bool → CRuleD16 → Prop} (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    j.IsTy → CDerOn 𝒪 𝓔 Ax (CRuleD16.Typing R) j := by
  induction h with
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ =>
    intro hj
    first
      | exact False.elim hj
      | (rule_by_tag SSA.V60339516.Ref.CDerOn <;> first
          | assumption
          | exact ⟨‹R _ _›, rfl⟩
          | (apply_assumption; exact trivial))

theorem CDerOn.proof_induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c j, R j.flag c →
      CStep 𝒪 𝓔 Ax (fun j => CDerOn 𝒪 𝓔 Ax R j ∧ motive j) c j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : motive j := by
  induction h <;>
    (refine hstep _ _ ‹R _ _› ?_
     rule_by_tag SSA.V60339516.Ref.CStep <;> first
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact fun j hj => ⟨‹∀ j, _ → CDerOn 𝒪 𝓔 Ax R j› j hj, ‹∀ j, _ → motive j› j hj⟩)

end Ref

end SSA.V60339516
