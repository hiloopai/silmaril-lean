module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaBeta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBeta.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
include hS hI hE hE'

/-- **(S7), let-β**: `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ | k : L ⊢ r[v/x] : P ! ε`. -/
theorem CDerOn.let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  Proofs.CDerOn.let_beta hS hI hE hE' h

/-- **(S7), ×-β**: `Γ | k : L ⊢ let (x, y) = (v, w); r : P ! ε` gives
`Γ | k : L ⊢ r[v/x, w/y] : P ! ε`. -/
theorem CDerOn.prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) :=
  Proofs.CDerOn.prod_beta hS hI hE hE' h

/-- **(S7), +-β, left**: `Γ | k : L ⊢ case ιl v of x. r₁ | y. r₂ : P ! ε` gives
`Γ | k : L ⊢ r₁[v/x] : P ! ε`. -/
theorem CDerOn.sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) :=
  Proofs.CDerOn.sum_beta_l hS hI hE hE' h

/-- **(S7), +-β, right**. -/
theorem CDerOn.sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) :=
  Proofs.CDerOn.sum_beta_r hS hI hE hE' h

/-- The rule let-β with the typing of the left side only. -/
theorem CDerOn.letBeta_left {b : Bool} (hc : R b .letBeta) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.let_ v r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.let_ v r) (r.subst₁ v) P) :=
  .letBeta hc h ((CDerOn.let_beta (h := h)) hS hI hE hE')

/-- The rule ×-β with the typing of the left side only. -/
theorem CDerOn.prodBeta_left {b : Bool} (hc : R b .prodBeta) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {w : Tm S .pure ξ.ctx B} {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.letpair (.pair v w) r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P) :=
  .prodBeta hc h ((CDerOn.prod_beta (h := h)) hS hI hE hE')

/-- The rule +-β, left, with the typing of the left side only. -/
theorem CDerOn.sumBetaL_left {b : Bool} (hc : R b .sumBetaL) {A B : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P) :=
  .sumBetaL hc h ((CDerOn.sum_beta_l (h := h)) hS hI hE hE')

/-- The rule +-β, right, with the typing of the left side only. -/
theorem CDerOn.sumBetaR_left {b : Bool} (hc : R b .sumBetaR) {A B : S.Ty} {v : Tm S .pure ξ.ctx B}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P) :=
  .sumBetaR hc h ((CDerOn.sum_beta_r (h := h)) hS hI hE hE')

end Short

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (letBeta_left let_beta prodBeta_left prod_beta sumBetaL_left
  sumBetaR_left sum_beta_l sum_beta_r)
end SSA.V60339516.Ref.CDerOn
