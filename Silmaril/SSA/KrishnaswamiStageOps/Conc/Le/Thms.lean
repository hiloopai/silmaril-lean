module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaLawLeft.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Conc.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

variable {Sg : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

namespace CDerOn

variable (H : Specified.Ref.ChoiceRules Sg 𝓔 Ax R b)

include H

/-- **The choice of two typed regions is typed.** -/
theorem choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn Sg 𝓔 Ax R (.reg .part L (CTm.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) :=
  proof_choice H h h'

/-- **Congruence for the choice**: `cong-op` and `cong-case`. -/
theorem congChoice {P : CAssn T Γ} {r₁ r₁' r₂ r₂' : CTm T Γ ξ l .reg}
    (h₁ : CDerOn Sg 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : CDerOn Sg 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm.choice r₁ r₂) (CTm.choice r₁' r₂') P) :=
  proof_congChoice H h₁ h₂

/-- **`r ⊕ r = r`**: `+-η` under `cong-op`, then `flip-discard`. -/
theorem choice_idem {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm.choice r r) r P) :=
  proof_choice_idem H h

/-- **`r ⊕ r' = r' ⊕ r`**, for two typed regions: `flip-swap`. -/
theorem choice_swap {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm.choice r r') (CTm.choice r' r) P) :=
  proof_choice_swap H h h'

/-- **`(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`**, for three typed regions: `flip-assoc`. -/
theorem choice_assoc {P : CAssn T Γ} {r₁ r₂ r₃ : CTm T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : CDerOn Sg 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : CDerOn Sg 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : CDerOn Sg 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm.choice (CTm.choice r₁ r₂) r₃)
      (CTm.choice r₁ (CTm.choice r₂ r₃)) P) :=
  proof_choice_assoc H h₁ h₂ h₃

/-! ## The order -/

/-- **`r ≤ r`.** -/
theorem le_refl {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) : CDerOn Sg 𝓔 Ax R (CJudg.le b L r r P) :=
  choice_idem H h

/-- **`r ≤ r'` and `r' ≤ r''` give `r ≤ r''`**:
`r ⊕ r'' = r ⊕ (r' ⊕ r'') = (r ⊕ r') ⊕ r'' = r' ⊕ r'' = r''`. -/
theorem le_trans {P : CAssn T Γ} {r r' r'' : CTm T Γ ξ l .reg} {ε ε' ε'' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (h'' : CDerOn Sg 𝓔 Ax R (.reg .part L r'' P ε''))
    (h₁ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r r' P)) (h₂ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r' r'' P)) :
    CDerOn Sg 𝓔 Ax R (CJudg.le b L r r'' P) :=
  .transReg H.trans (congChoice H (.reflReg H.refl h) (.symmReg H.symm h₂))
    (.transReg H.trans (.symmReg H.symm (choice_assoc H h h' h''))
      (.transReg H.trans (congChoice H h₁ (.reflReg H.refl h'')) h₂))

/-- **`r ≤ r'` and `r' ≤ r` give `r = r'`**: `r = r' ⊕ r = r ⊕ r' = r'`. -/
theorem le_antisymm {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (h₁ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r r' P)) (h₂ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r' r P)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .transReg H.trans (.symmReg H.symm h₂) (.transReg H.trans (choice_swap H h' h) h₁)

/-- **`r = r'` gives `r ≤ r'`.** -/
theorem le_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε' : 𝓔.E Γ}
    (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (he : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn Sg 𝓔 Ax R (CJudg.le b L r r' P) :=
  .transReg H.trans (congChoice H he (.reflReg H.refl h')) (choice_idem H h')

/-- **`r = r'` gives `r' ≤ r`.** -/
theorem ge_of_eq {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (he : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) : CDerOn Sg 𝓔 Ax R (CJudg.le b L r' r P) :=
  le_of_eq H h (.symmReg H.symm he)

/-- **`r ≤ r ⊕ r'`**: `r ⊕ (r ⊕ r') = (r ⊕ r) ⊕ r' = r ⊕ r'`. -/
theorem le_choice_left {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn Sg 𝓔 Ax R (CJudg.le b L r (CTm.choice r r') P) :=
  .transReg H.trans (.symmReg H.symm (choice_assoc H h h h'))
    (congChoice H (choice_idem H h) (.reflReg H.refl h'))

/-- **`r' ≤ r ⊕ r'`**: `r' ⊕ (r ⊕ r') = r' ⊕ (r' ⊕ r) = (r' ⊕ r') ⊕ r = r' ⊕ r = r ⊕ r'`. -/
theorem le_choice_right {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn Sg 𝓔 Ax R (CJudg.le b L r' (CTm.choice r r') P) :=
  proof_le_choice_right H h h'

/-- **`r ≤ s` and `r' ≤ s` give `r ⊕ r' ≤ s`**: `(r ⊕ r') ⊕ s = r ⊕ (r' ⊕ s) = r ⊕ s = s`.
With the two above, `⊕` is the join. -/
theorem choice_le {P : CAssn T Γ} {r r' s : CTm T Γ ξ l .reg} {ε ε' δ : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (hs : CDerOn Sg 𝓔 Ax R (.reg .part L s P δ))
    (h₁ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r s P)) (h₂ : CDerOn Sg 𝓔 Ax R (CJudg.le b L r' s P)) :
    CDerOn Sg 𝓔 Ax R (CJudg.le b L (CTm.choice r r') s P) :=
  .transReg H.trans (choice_assoc H h h' hs)
    (.transReg H.trans (congChoice H (.reflReg H.refl h) h₂) h₁)

end CDerOn

end Ref

end SSA.Lockset
