module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBeta.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

/-! ### A substitution for the newest variable, after a weakening -/

theorem Assn.substS_id (P : Assn I Γ) : P.substS (Subst.id Γ) = P :=
  Assn.ext fun γ => by
    show P.sat (I.substEnv (Subst.id Γ) γ) = P.sat γ
    rw [I.substEnv_id]

theorem Assn.substS_wk_cons {A : S.Ty} (P : Assn I Γ) (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (P.wk (A := A)).substS (σ.cons v) = P.substS σ := rfl

theorem LTyR.substS_id : {l : S.LTy} → (L : LTyR I Γ l) → L.substS (Subst.id Γ) = L :=
  @LTyR.proof_substS_id 𝔸 _ _ S 𝒟 W _ I Γ

theorem LTyR.substS_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : {l : S.LTy} →
    (L : LTyR I Γ l) → (L.wk (A := A)).substS (σ.cons v) = L.substS σ :=
  @LTyR.proof_substS_wk_cons 𝔸 _ _ S 𝒟 W _ I Γ Δ A σ v

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlg.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  CEffAlg.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOn.let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOn.prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  CDerOn.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOn.sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  CDerOn.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOn.sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  CDerOn.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOn.letBeta_left {b : Bool} (hc : R b .letBeta) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOn.prodBeta_left {b : Bool} (hc : R b .prodBeta) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {w : Tm S .pure ξ.ctx B} {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOn.sumBetaL_left {b : Bool} (hc : R b .sumBetaL) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOn.sumBetaR_left {b : Bool} (hc : R b .sumBetaR) {A B : S.Ty} {v : Tm S .pure ξ.ctx B}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA.Designated
