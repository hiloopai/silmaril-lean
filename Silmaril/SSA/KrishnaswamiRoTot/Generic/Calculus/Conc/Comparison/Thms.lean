module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Thms

/-!
# Restricting the new rule set to the preceding calculus

Silmaril comparison of **Neel Krishnaswami**'s concurrent rules in *ssa-v2* at
`a743ddf418004dd17b504a146be59e99a84b64d5` and
`029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
These transport lemmas are independent additions.
-/

@[expose] public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref
open Specified.Ref (OpSpecs)

/-- Identify each old rule by its constructor name. -/
def CRule.ofPrevious (c : SSA.Ref.CRuleD16) : CRule := by
  cases c <;> rule_by_tag SSA.V029ee33c.Ref.CRule

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → CRule → Prop} {j : CJudg T 𝓔}

/-- An old derivation lifts with exactly the permissions on the old names. -/
theorem CDerOn.ofPrevious
    (h : Va743ddf4.Ref.CDerOn 𝒪 𝓔 Ax (fun b c => R b (CRule.ofPrevious c)) j) :
    CDerOn 𝒪 𝓔 Ax R j := by
  induction h <;> (rule_by_tag SSA.V029ee33c.Ref.CDerOn <;> assumption)

/-- Disabling only the total read-only rule suffices for descent. -/
theorem CDerOn.toPrevious (hT : ¬ R false .roInvTot) (h : CDerOn 𝒪 𝓔 Ax R j) :
    Va743ddf4.Ref.CDerOn 𝒪 𝓔 Ax (fun b c => R b (CRule.ofPrevious c)) j := by
  induction h with
  | roInvTot hc => exact absurd hc hT
  | _ => rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> assumption

/-- The previous calculus is the restriction along the inclusion of rule names. -/
theorem CDerOn.iff_previous (hT : ¬ R false .roInvTot) :
    CDerOn 𝒪 𝓔 Ax R j ↔ Va743ddf4.Ref.CDerOn 𝒪 𝓔 Ax (fun b c => R b (CRule.ofPrevious c)) j :=
  ⟨CDerOn.toPrevious hT, CDerOn.ofPrevious⟩

/-- Earlier unrestricted derivations keep their judgement and both equality flags. -/
theorem CDer.ofPrevious (h : Va743ddf4.Ref.CDer 𝒪 𝓔 Ax j) : CDer 𝒪 𝓔 Ax j :=
  (CDerOn.ofPrevious (R := fun _ _ => True) h.toOn).toCDer

end SSA.V029ee33c.Ref
