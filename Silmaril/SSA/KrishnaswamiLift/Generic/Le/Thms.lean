module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (H : Vff77e904.Ref.ChoiceRules 𝒪 𝓔 Ax R b)
include H

/-- **The choice of two typed regions is typed.** -/
theorem CDerOn.choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.reg .part L (CTm.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) :=
  Proofs.CDerOn.choice H h h'

/-- **Congruence for the choice**: `cong-op` and `cong-case`. -/
theorem CDerOn.congChoice {P : CAssn T Γ} {r₁ r₁' r₂ r₂' : CTm T Γ ξ l .reg}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r₁ r₂) (CTm.choice r₁' r₂') P) :=
  Proofs.CDerOn.congChoice H h₁ h₂

/-- **`r ⊕ r = r`**: `+-η` under `cong-op`, then `flip-discard`. -/
theorem CDerOn.choice_idem {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r) r P) :=
  Proofs.CDerOn.choice_idem H h

/-- **`r ⊕ r' = r' ⊕ r`**, for two typed regions: `flip-swap`. -/
theorem CDerOn.choice_swap {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r') (CTm.choice r' r) P) :=
  Proofs.CDerOn.choice_swap H h h'

/-- **`(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`**, for three typed regions: `flip-assoc`. -/
theorem CDerOn.choice_assoc {P : CAssn T Γ} {r₁ r₂ r₃ : CTm T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice (CTm.choice r₁ r₂) r₃)
      (CTm.choice r₁ (CTm.choice r₂ r₃)) P) :=
  Proofs.CDerOn.choice_assoc H h₁ h₂ h₃

/-- **`r ≤ r`.** -/
theorem CDerOn.le_refl {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r P) :=
  CDerOn.choice_idem H h

/-- **`r ≤ r'` and `r' ≤ r''` give `r ≤ r''`**:
`r ⊕ r'' = r ⊕ (r' ⊕ r'') = (r ⊕ r') ⊕ r'' = r' ⊕ r'' = r''`. -/
theorem CDerOn.le_trans {P : CAssn T Γ} {r r' r'' : CTm T Γ ξ l .reg} {ε ε' ε'' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (h'' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r'' P ε''))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P))
    (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r'' P)) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r'' P) :=
  .transReg H.trans (CDerOn.congChoice H (.reflReg H.refl h) (.symmReg H.symm h₂))
    (.transReg H.trans (.symmReg H.symm (CDerOn.choice_assoc H h h' h''))
      (.transReg H.trans (CDerOn.congChoice H h₁ (.reflReg H.refl h'')) h₂))

/-- **`r ≤ r'` and `r' ≤ r` give `r = r'`**: `r = r' ⊕ r = r ⊕ r' = r'`. -/
theorem CDerOn.le_antisymm {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P))
    (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r P)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P) :=
  .transReg H.trans (.symmReg H.symm h₂) (.transReg H.trans (CDerOn.choice_swap H h' h) h₁)

/-- **`r = r'` gives `r ≤ r'`.** -/
theorem CDerOn.le_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε' : 𝓔.E Γ}
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (he : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P) :=
  .transReg H.trans (CDerOn.congChoice H he (.reflReg H.refl h')) (CDerOn.choice_idem H h')

/-- **`r = r'` gives `r' ≤ r`.** -/
theorem CDerOn.ge_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε))
    (he : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r P) :=
  CDerOn.le_of_eq H h (.symmReg H.symm he)

/-- **`r ≤ r ⊕ r'`**: `r ⊕ (r ⊕ r') = (r ⊕ r) ⊕ r' = r ⊕ r'`. -/
theorem CDerOn.le_choice_left {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r (CTm.choice r r') P) :=
  .transReg H.trans (.symmReg H.symm (CDerOn.choice_assoc H h h h'))
    (CDerOn.congChoice H (CDerOn.choice_idem H h) (.reflReg H.refl h'))

/-- **`r' ≤ r ⊕ r'`**: `r' ⊕ (r ⊕ r') = r' ⊕ (r' ⊕ r) = (r' ⊕ r') ⊕ r = r' ⊕ r = r ⊕ r'`. -/
theorem CDerOn.le_choice_right {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' (CTm.choice r r') P) :=
  Proofs.CDerOn.le_choice_right H h h'

/-- **`r ≤ s` and `r' ≤ s` give `r ⊕ r' ≤ s`**: `(r ⊕ r') ⊕ s = r ⊕ (r' ⊕ s) = r ⊕ s = s`.
With the two above, `⊕` is the join. -/
theorem CDerOn.choice_le {P : CAssn T Γ} {r r' s : CTm T Γ ξ l .reg} {ε ε' δ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (hs : CDerOn 𝒪 𝓔 Ax R (.reg .part L s P δ))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r s P))
    (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' s P)) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L (CTm.choice r r') s P) :=
  .transReg H.trans (CDerOn.choice_assoc H h h' hs)
    (.transReg H.trans (CDerOn.congChoice H (.reflReg H.refl h) h₂) h₁)

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (choice choice_assoc choice_idem choice_le choice_swap congChoice
  ge_of_eq le_antisymm le_choice_left le_choice_right le_of_eq le_refl le_trans)
end SSA.V60339516.Ref.CDerOn
