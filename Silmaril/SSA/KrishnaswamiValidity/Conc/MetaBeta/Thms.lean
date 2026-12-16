module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBeta.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CEffAlg.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  Graded.CEffAlg.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem Graded.CDerOn.let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm9BA T (A :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  Graded.CDerOn.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem Graded.CDerOn.prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  Graded.CDerOn.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem Graded.CDerOn.sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  Graded.CDerOn.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem Graded.CDerOn.sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  Graded.CDerOn.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem Graded.CDerOn.letBeta_left {b : Bool} (hc : R b .letBeta) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem Graded.CDerOn.prodBeta_left {b : Bool} (hc : R b .prodBeta) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {w : Tm S .pure ξ.ctx B} {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem Graded.CDerOn.sumBetaL_left {b : Bool} (hc : R b .sumBetaL) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem Graded.CDerOn.sumBetaR_left {b : Bool} (hc : R b .sumBetaR) {A B : S.Ty} {v : Tm S .pure ξ.ctx B}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA
