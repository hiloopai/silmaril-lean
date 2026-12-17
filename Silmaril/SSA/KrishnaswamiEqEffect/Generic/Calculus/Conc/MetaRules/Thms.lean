module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRules.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.

-/

@[expose] public section

namespace SSA.Va743ddf4.Ref

open SSA.Designated SSA.Designated.Ref
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

theorem CDerOn.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CDerOn 𝒪 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> first | assumption | exact hR _ _ ‹_›)

theorem CDerOn.toCDer {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDer 𝒪 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Va743ddf4.Ref.CDer <;> assumption)

theorem CDer.toOn {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) : CDerOn 𝒪 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> first | assumption | exact trivial)

theorem CDerOn.withEq {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) j :=
  h.mono fun _ _ hc => Or.inl hc

theorem CRule.WithEq.noEqEffect {R : Bool → CRuleD16 → Prop} (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab) (b : Bool) :
    ¬ CRule.WithEq R b .eqEffectReg ∧ ¬ CRule.WithEq R b .eqEffectLab :=
  ⟨fun h => h.elim (hE b) (fun h => Bool.noConfusion h),
    fun h => h.elim (hE' b) (fun h => Bool.noConfusion h)⟩

theorem CDerOn.typing {R : Bool → CRuleD16 → Prop} (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    j.IsTy → CDerOn 𝒪 𝓔 Ax (CRuleD16.Typing R) j :=
  CDerOn.proof_typing hE hE' h

theorem cDer_iff_on {j : CJudg T 𝓔} : CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax (fun _ _ => True) j :=
  ⟨CDer.toOn, CDerOn.toCDer⟩

theorem CStep.mono {X Y : CJudg T 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : CRuleD16} {b : Bool}
    {j : CJudg T 𝓔} (h : CStep 𝒪 𝓔 Ax X c b j) : CStep 𝒪 𝓔 Ax Y c b j := by
  cases h <;> (rule_by_tag SSA.Va743ddf4.Ref.CStep <;>
    first | assumption | exact hX _ ‹_› | exact fun j hj => hX j (‹∀ j, _ → X j› j hj))

/-- Outside effect transfer, the rule index is the flag of the conclusion. -/
theorem CStep.flag_eq {X : CJudg T 𝓔 → Prop} {c : CRuleD16} {b : Bool} {j : CJudg T 𝓔}
    (h : CStep 𝒪 𝓔 Ax X c b j) (hc : c ≠ .eqEffectReg) (hc' : c ≠ .eqEffectLab) :
    b = j.flag := by
  cases h <;> first | rfl | exact absurd rfl hc | exact absurd rfl hc'

/-- Recover an enabled rule and its index for the last step of the derivation. -/
theorem CDerOn.step {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    ∃ c b, R b c ∧ CStep 𝒪 𝓔 Ax (CDerOn 𝒪 𝓔 Ax R) c b j := by
  cases h <;> exact ⟨_, _, ‹_›, by constructor <;> assumption⟩

theorem CStep.toOn {R : Bool → CRuleD16 → Prop} {c : CRuleD16} {b : Bool} {j : CJudg T 𝓔}
    (hc : R b c) (h : CStep 𝒪 𝓔 Ax (CDerOn 𝒪 𝓔 Ax R) c b j) : CDerOn 𝒪 𝓔 Ax R j := by
  cases h <;> (rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> assumption)

theorem CDerOn.induction_step {R : Bool → CRuleD16 → Prop} {motive : CJudg T 𝓔 → Prop}
    (hstep : ∀ c b j, R b c →
      CStep 𝒪 𝓔 Ax (fun j => CDerOn 𝒪 𝓔 Ax R j ∧ motive j) c b j → motive j)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : motive j :=
  CDerOn.proof_induction_step hstep h

end SSA.Va743ddf4.Ref
