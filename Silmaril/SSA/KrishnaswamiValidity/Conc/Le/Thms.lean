module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Le.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

namespace Graded.CDerOn

variable (H : Graded.ChoiceRules Sg 𝓔 Ax R b)

include H

/-- **The choice of two typed regions is typed.** -/
theorem choice {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (CTm9BA.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) :=
  proof_choice H h h'

/-- **Congruence for the choice**: `cong-op` and `cong-case`. -/
theorem congChoice {P : CAssnD16 T Γ} {r₁ r₁' r₂ r₂' : CTm9BA T Γ ξ l .reg}
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r₁ r₂) (CTm9BA.choice r₁' r₂') P) :=
  proof_congChoice H h₁ h₂

/-- **`r ⊕ r = r`**: `+-η` under `cong-op`, then `flip-discard`. -/
theorem choice_idem {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r r) r P) :=
  proof_choice_idem H h

/-- **`r ⊕ r' = r' ⊕ r`**, for two typed regions: `flip-swap`. -/
theorem choice_swap {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r r') (CTm9BA.choice r' r) P) :=
  proof_choice_swap H h h'

/-- **`(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`**, for three typed regions: `flip-assoc`. -/
theorem choice_assoc {P : CAssnD16 T Γ} {r₁ r₂ r₃ : CTm9BA T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃)
      (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P) :=
  proof_choice_assoc H h₁ h₂ h₃

/-! ## The order -/

/-- **`r ≤ r`.** -/
theorem le_refl {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r r P) :=
  choice_idem H h

/-- **`r ≤ r'` and `r' ≤ r''` give `r ≤ r''`**:
`r ⊕ r'' = r ⊕ (r' ⊕ r'') = (r ⊕ r') ⊕ r'' = r' ⊕ r'' = r''`. -/
theorem le_trans {P : CAssnD16 T Γ} {r r' r'' : CTm9BA T Γ ξ l .reg} {ε ε' ε'' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (h'' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r'' P ε''))
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r r' P)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' r'' P)) :
    Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r r'' P) :=
  .transReg H.trans (congChoice H (.reflReg H.refl h) (.symmReg H.symm h₂))
    (.transReg H.trans (.symmReg H.symm (choice_assoc H h h' h''))
      (.transReg H.trans (congChoice H h₁ (.reflReg H.refl h'')) h₂))

/-- **`r ≤ r'` and `r' ≤ r` give `r = r'`**: `r = r' ⊕ r = r ⊕ r' = r'`. -/
theorem le_antisymm {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r r' P)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' r P)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .transReg H.trans (.symmReg H.symm h₂) (.transReg H.trans (choice_swap H h' h) h₁)

/-- **`r = r'` gives `r ≤ r'`.** -/
theorem le_of_eq {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε' : 𝓔.E Γ}
    (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r r' P) :=
  .transReg H.trans (congChoice H he (.reflReg H.refl h')) (choice_idem H h')

/-- **`r = r'` gives `r' ≤ r`.** -/
theorem ge_of_eq {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' r P) :=
  le_of_eq H h (.symmReg H.symm he)

/-- **`r ≤ r ⊕ r'`**: `r ⊕ (r ⊕ r') = (r ⊕ r) ⊕ r' = r ⊕ r'`. -/
theorem le_choice_left {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r (CTm9BA.choice r r') P) :=
  .transReg H.trans (.symmReg H.symm (choice_assoc H h h h'))
    (congChoice H (choice_idem H h) (.reflReg H.refl h'))

/-- **`r' ≤ r ⊕ r'`**: `r' ⊕ (r ⊕ r') = r' ⊕ (r' ⊕ r) = (r' ⊕ r') ⊕ r = r' ⊕ r = r ⊕ r'`. -/
theorem le_choice_right {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' (CTm9BA.choice r r') P) :=
  proof_le_choice_right H h h'

/-- **`r ≤ s` and `r' ≤ s` give `r ⊕ r' ≤ s`**: `(r ⊕ r') ⊕ s = r ⊕ (r' ⊕ s) = r ⊕ s = s`.
With the two above, `⊕` is the join. -/
theorem choice_le {P : CAssnD16 T Γ} {r r' s : CTm9BA T Γ ξ l .reg} {ε ε' δ : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε'))
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L s P δ))
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r s P)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' s P)) :
    Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L (CTm9BA.choice r r') s P) :=
  .transReg H.trans (choice_assoc H h h' hs)
    (.transReg H.trans (congChoice H (.reflReg H.refl h) h₂) h₁)

end Graded.CDerOn

end Ref

end SSA
