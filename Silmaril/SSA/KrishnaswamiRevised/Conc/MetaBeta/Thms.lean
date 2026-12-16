module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlgRev.subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε :=
  CEffAlgRev.proof_subst_wk_cons σ v ε

/-! ### let-β, ×-β, +-β -/

section Short

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOnRev.let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOnRev.proof_let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOnRev.prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  CDerOnRev.proof_prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOnRev.sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  CDerOnRev.proof_sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOnRev.sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  CDerOnRev.proof_sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOnRev.letBeta_left (hc : R .letBeta) {b : Bool} {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h (h.let_beta hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOnRev.prodBeta_left (hc : R .prodBeta) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ A}
    {w : Tm S .pure Γ B} {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h (h.prod_beta hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOnRev.sumBetaL_left (hc : R .sumBetaL) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ A}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h (h.sum_beta_l hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOnRev.sumBetaR_left (hc : R .sumBetaR) {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ B}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h (h.sum_beta_r hS hI hE hE')

end Short

end Ref

end SSA
