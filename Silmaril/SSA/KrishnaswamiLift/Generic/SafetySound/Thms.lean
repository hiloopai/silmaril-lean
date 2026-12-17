module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetySound.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

section On

variable (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {R : Bool → CRuleD16 → Prop} (hRo : ¬ R false .roInv)
  (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
include hRo hR hR'

/-- **The safety half of soundness**: a judgement derivable with a set of rules that has no
`ro-inv` and no `eq-effect` has its safety clause in the relation.  The three rules are rules of
typing, so the set is asked to lack them at the flag `false`. -/
theorem CDerOn.safeIn {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : j.TySafeIn 𝒮 :=
  Vff77e904.Ref.CDerOn.safeIn 𝒮 hRo hR hR' h.toPrevious

/-- **A typed region is valid in the relation of its mode**, if it is derivable without `ro-inv`
and `eq-effect`. -/
theorem CDerOn.reg_validIn {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : (𝒮.rel μ).ValidReg L r P :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

/-- **A typed label term is valid in the relation of its mode**, at each exit. -/
theorem CDerOn.lab_validIn {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) : (𝒮.rel μ).ValidLab L t M :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

end On

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (lab_validIn reg_validIn safeIn)
end SSA.V60339516.Ref.CDerOn
