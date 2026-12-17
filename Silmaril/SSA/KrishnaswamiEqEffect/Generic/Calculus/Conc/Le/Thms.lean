module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Le

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Le.lean`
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

namespace CDerOn

variable (H : Vff77e904.Ref.ChoiceRules 𝒪 𝓔 Ax R b)

include H

theorem choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.reg .part L (CTm.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) :=
  proof_choice H h h'

theorem congChoice {P : CAssn T Γ} {r₁ r₁' r₂ r₂' : CTm T Γ ξ l .reg}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r₁ r₂) (CTm.choice r₁' r₂') P) :=
  proof_congChoice H h₁ h₂

theorem choice_idem {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r) r P) :=
  proof_choice_idem H h

theorem choice_swap {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r') (CTm.choice r' r) P) :=
  proof_choice_swap H h h'

theorem choice_assoc {P : CAssn T Γ} {r₁ r₂ r₃ : CTm T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice (CTm.choice r₁ r₂) r₃)
      (CTm.choice r₁ (CTm.choice r₂ r₃)) P) :=
  proof_choice_assoc H h₁ h₂ h₃

theorem le_refl {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r P) :=
  choice_idem H h

theorem le_trans {P : CAssn T Γ} {r r' r'' : CTm T Γ ξ l .reg} {ε ε' ε'' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (h'' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r'' P ε''))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r'' P)) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r'' P) :=
  proof_le_trans H h h' h'' h₁ h₂

theorem le_antisymm {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r P)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P) :=
  .transReg H.trans (.symmReg H.symm h₂) (.transReg H.trans (choice_swap H h' h) h₁)

theorem le_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε' : 𝓔.E Γ}
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (he : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P) :=
  .transReg H.trans (congChoice H he (.reflReg H.refl h')) (choice_idem H h')

theorem ge_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε))
    (he : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r P) :=
  le_of_eq H h (.symmReg H.symm he)

theorem le_choice_left {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r (CTm.choice r r') P) :=
  .transReg H.trans (.symmReg H.symm (choice_assoc H h h h'))
    (congChoice H (choice_idem H h) (.reflReg H.refl h'))

theorem le_choice_right {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' (CTm.choice r r') P) :=
  proof_le_choice_right H h h'

theorem choice_le {P : CAssn T Γ} {r r' s : CTm T Γ ξ l .reg} {ε ε' δ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (hs : CDerOn 𝒪 𝓔 Ax R (.reg .part L s P δ))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r s P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' s P)) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L (CTm.choice r r') s P) :=
  .transReg H.trans (choice_assoc H h h' hs)
    (.transReg H.trans (congChoice H (.reflReg H.refl h) h₂) h₁)

end CDerOn

end Ref

end SSA.Va743ddf4
