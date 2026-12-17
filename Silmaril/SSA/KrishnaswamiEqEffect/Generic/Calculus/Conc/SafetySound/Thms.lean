module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.SafetySound

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/SafetySound.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CStep.safeIn (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {X : CJudg T 𝓔 → Prop} {c : CRuleD16}
    {b : Bool} (hro : c ≠ .roInv) (hee : c ≠ .eqEffectReg) (hee' : c ≠ .eqEffectLab)
    (hX : ∀ j, X j → j.TySafeIn 𝒮) {j : CJudg T 𝓔} (h : CStep 𝒪 𝓔 Ax X c b j) :
    j.TySafeIn 𝒮 :=
  CStep.proof_safeIn 𝒮 hro hee hee' hX h

section On

variable (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {R : Bool → CRuleD16 → Prop} (hRo : ¬ R false .roInv)
  (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)

include hRo hR hR'

theorem CDerOn.safeIn {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : j.TySafeIn 𝒮 :=
  CDerOn.proof_safeIn 𝒮 hRo hR hR' h

theorem CDerOn.reg_validIn {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : (𝒮.rel μ).ValidReg L r P :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

theorem CDerOn.lab_validIn {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) : (𝒮.rel μ).ValidLab L t M :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

end On

end Ref

end SSA.Va743ddf4
