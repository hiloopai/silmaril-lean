module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-! ## `observe` -/

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_observe9BA (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top)) :
    AgreeAt9BA (.observe A P r) (r.gsubst₁ e) R :=
  proof_agreeAt_observe9BA hW1 e r hf hR

/-- The continuation after two steps is supported by the names known. -/
theorem funSupports_ccont₂9BA {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_ccont₂9BA r γ j₁ j₂ hj₁ hj₂ hD

theorem den_lam_apply9BA {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTm9BA.lam r).den γ a = r.den (γ, a) := by
  simp only [CTm9BA.den]

/-- The tree of a region with its two newest variables in the other order. -/
theorem den_swap9BA {A B : S.Ty} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren MRen.swap9BA).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) :=
    by
  rw [CTm9BA.den_ren, ModelD16.renEnv_swap]

/-- `observe-discard`: an `observe` whose witness is not used.  Nothing is asked: the safety of
the left tree gives that the family is functional and that the part has a member of it. -/
theorem agreeAt_observeDiscard9BA (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTm9BA T Γ ξ l .reg) : AgreeAt9BA (.observe A P r.wkG) r R :=
  proof_agreeAt_observeDiscard9BA hW1 P r

end Ref

end SSA
