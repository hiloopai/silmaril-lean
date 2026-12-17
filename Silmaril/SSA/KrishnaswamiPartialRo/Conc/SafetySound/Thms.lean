module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.SafetySound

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

theorem CStep.toPrevious {X : CJudg T 𝓔 → Prop} {c : CRuleD16}
    (h : CStep 𝒪 𝓔 Ax X c j) : Vff77e904.Ref.CStep 𝒪 𝓔 Ax X c j :=
  Proofs.CStep.toPrevious h

theorem CDerOn.toPrevious (h : CDerOn 𝒪 𝓔 Ax R j) : Vff77e904.Ref.CDerOn 𝒪 𝓔 Ax R j :=
  Proofs.CDerOn.toPrevious h

theorem CDerOn.ofPrevious (off : ¬ R false .roInv) (h : Vff77e904.Ref.CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax R j :=
  Proofs.CDerOn.ofPrevious off h

theorem CStep.safeIn (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {X : CJudg T 𝓔 → Prop} {c : CRuleD16}
    (hro : c ≠ .roInv) (hee : c ≠ .eqEffectReg) (hee' : c ≠ .eqEffectLab)
    (hX : ∀ j, X j → j.TySafeIn 𝒮) {j : CJudg T 𝓔} (h : CStep 𝒪 𝓔 Ax X c j) :
    j.TySafeIn 𝒮 :=
  Vff77e904.Ref.CStep.safeIn 𝒮 hro hee hee' hX h.toPrevious

end SSA.V60339516.Ref
