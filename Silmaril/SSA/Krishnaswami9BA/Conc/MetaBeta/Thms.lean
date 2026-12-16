module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBeta.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CEffAlg9BA.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  CEffAlg9BA.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOn9BA.let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm9BA T (A :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn9BA.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOn9BA.prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  CDerOn9BA.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOn9BA.sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  CDerOn9BA.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOn9BA.sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  CDerOn9BA.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOn9BA.letBeta_left {b : Bool} (hc : R b .letBeta) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOn9BA.prodBeta_left {b : Bool} (hc : R b .prodBeta) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {w : Tm S .pure ξ.ctx B} {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOn9BA.sumBetaL_left {b : Bool} (hc : R b .sumBetaL) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOn9BA.sumBetaR_left {b : Bool} (hc : R b .sumBetaR) {A B : S.Ty} {v : Tm S .pure ξ.ctx B}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA
