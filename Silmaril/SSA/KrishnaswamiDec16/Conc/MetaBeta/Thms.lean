module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

/-! ### A substitution for the newest variable, after a weakening -/

theorem AssnD16.substS_id (P : AssnD16 I Γ) : P.substS (Subst.id Γ) = P :=
  AssnD16.ext fun γ => by
    show P.sat (I.substEnv (Subst.id Γ) γ) = P.sat γ
    rw [I.substEnv_id]

theorem AssnD16.substS_wk_cons {A : S.Ty} (P : AssnD16 I Γ) (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (P.wk (A := A)).substS (σ.cons v) = P.substS σ := rfl

theorem LTyRD16.substS_id : {l : S.LTy} → (L : LTyRD16 I Γ l) → L.substS (Subst.id Γ) = L :=
  @LTyRD16.proof_substS_id 𝔸 _ _ S W _ I Γ

theorem LTyRD16.substS_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : {l : S.LTy} →
    (L : LTyRD16 I Γ l) → (L.wk (A := A)).substS (σ.cons v) = L.substS σ :=
  @LTyRD16.proof_substS_wk_cons 𝔸 _ _ S W _ I Γ Δ A σ v

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CEffAlgD16.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  CEffAlgD16.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOnD16.let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTmD16 T (A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOnD16.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOnD16.prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  CDerOnD16.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOnD16.sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTmD16 T (A :: Γ) l .reg}
    {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  CDerOnD16.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOnD16.sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTmD16 T (A :: Γ) l .reg}
    {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  CDerOnD16.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOnD16.letBeta_left {b : Bool} (hc : R b .letBeta) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTmD16 T (A :: Γ) l .reg} (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOnD16.prodBeta_left {b : Bool} (hc : R b .prodBeta) {A B : S.Ty} {v : Tm S .pure Γ A}
    {w : Tm S .pure Γ B} {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOnD16.sumBetaL_left {b : Bool} (hc : R b .sumBetaL) {A B : S.Ty} {v : Tm S .pure Γ A}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOnD16.sumBetaR_left {b : Bool} (hc : R b .sumBetaR) {A B : S.Ty} {v : Tm S .pure Γ B}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA
