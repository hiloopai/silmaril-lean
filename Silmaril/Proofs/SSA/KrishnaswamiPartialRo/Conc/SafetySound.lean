module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms

/-! Compatibility with **Neel Krishnaswami**'s `lean/SSA/Generic/Calculus/Conc/SafetySound.lean`
at `60339516e2b6f1faa0aac140207081adfca4c53e`. Silmaril proves the rule inclusions
and reuses his preceding one-step safety proof. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.V60339516.Ref

open Designated Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}
  {𝒪 : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}

theorem Proofs.CStep.toPrevious {X : CJudg T 𝓔 → Prop} {c : CRuleD16}
    (h : CStep 𝒪 𝓔 Ax X c j) : Vff77e904.Ref.CStep 𝒪 𝓔 Ax X c j := by
  cases h with
  | roInv h hr F' F free δ => exact .roInv .part h hr F' F (fun _ => free) δ
  | _ => rule_by_tag SSA.Vff77e904.Ref.CStep <;> assumption

theorem Proofs.CDerOn.toPrevious (h : CDerOn 𝒪 𝓔 Ax R j) : Vff77e904.Ref.CDerOn 𝒪 𝓔 Ax R j := by
  induction h with
  | roInv hc _ hr F' F free δ ih => exact .roInv hc .part ih hr F' F (fun _ => free) δ
  | _ => rule_by_tag SSA.Vff77e904.Ref.CDerOn <;> assumption

theorem Proofs.CDerOn.ofPrevious (off : ¬ R false .roInv) (h : Vff77e904.Ref.CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax R j := by
  induction h with
  | roInv hc => exact (off hc).elim
  | _ => rule_by_tag SSA.V60339516.Ref.CDerOn <;> assumption

end SSA.V60339516.Ref
