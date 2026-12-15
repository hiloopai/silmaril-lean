module

public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) The β rules preserve typing, from left to right (notes/concurrent/theorems.md 6.1)

Each β rule of `CDer` has the typings of its two sides as premises.  Here the typing of the right
side is derived from that of the left side, for a derivation without `ro-inv` and `eq-effect`
whose set of rules has the rules of the block of (S6).

* `CDerOn.let_beta`, `CDerOn.prod_beta`, `CDerOn.sum_beta_l`, `CDerOn.sum_beta_r`: **let-β, ×-β, +-β**:
  the right side has the type and the effect of the left side.  By the inversion of the rule
  (`CDerOn.let_inv`, …, `Conc/MetaInv.lean`) and (S3).
* `CDerOn.letBeta_left`, `CDerOn.prodBeta_left`, `CDerOn.sumBetaL_left`, `CDerOn.sumBetaR_left`: the rule
  of equality with the typing of the left side only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

/-! ### A substitution for the newest variable, after a weakening -/

theorem Assn.substS_id (P : Assn I Γ) : P.substS (Subst.id Γ) = P :=
  Assn.ext fun γ => by
    show P.sat (I.substEnv (Subst.id Γ) γ) = P.sat γ
    rw [I.substEnv_id]

theorem Assn.substS_wk_cons {A : S.Ty} (P : Assn I Γ) (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (P.wk (A := A)).substS (σ.cons v) = P.substS σ := rfl

theorem LTyR.substS_id : {l : S.LTy} → (L : LTyR I Γ l) → L.substS (Subst.id Γ) = L :=
  @LTyR.proof_substS_id 𝔸 _ _ S W _ I Γ

theorem LTyR.substS_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : {l : S.LTy} →
    (L : LTyR I Γ l) → (L.wk (A := A)).substS (σ.cons v) = L.substS σ :=
  @LTyR.proof_substS_wk_cons 𝔸 _ _ S W _ I Γ Δ A σ v

theorem Subst.wk_comp_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (Subst.ofRen (Ren.wk (A := A))).comp (σ.cons v) = σ :=
  Subst.proof_wk_comp_cons σ v

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlg.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  CEffAlg.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOn.let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOn.prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  CDerOn.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOn.sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  CDerOn.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOn.sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  CDerOn.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOn.letBeta_left (hc : R .letBeta) {b : Bool} {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOn.prodBeta_left (hc : R .prodBeta) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ A}
    {w : Tm S .pure Γ B} {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOn.sumBetaL_left (hc : R .sumBetaL) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ A}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOn.sumBetaR_left (hc : R .sumBetaR) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ B}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA
