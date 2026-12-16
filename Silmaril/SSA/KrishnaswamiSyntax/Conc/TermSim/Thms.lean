module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.TermSim.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.TermSim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermSim.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W}

variable {T : ThrModel I}

namespace CTm.Sim

/-- `∼` is reflexive. -/
theorem refl : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (r : CTm T Γ ξ l P) → Sim r
    r :=
  @proof_refl 𝔸 _ _ S W _ I T

/-- **Instances of related terms by substitutions with the same meaning are related.** -/
theorem subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r r' : CTm T Γ ξ l P} (h : Sim r r')
    :
    ∀ {Δ : Ctx S} {ζ : Comp Δ} {σ σ' : MSubst ξ ζ}, I.substEnv σ.all = I.substEnv σ'.all →
      Sim (r.subst σ) (r'.subst σ') :=
  @proof_subst 𝔸 _ _ S W _ I T Γ ξ l P r r' h

/-- Weakenings of related terms are related. -/
theorem wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r r' : CTm T Γ ξ l P} (h : Sim r r')
    (A : S.Ty) :
    Sim (r.wk (A := A)) r'.wk := by
  rw [CTm.wk_eq_subst, CTm.wk_eq_subst]
  exact h.subst rfl

/-- Weakenings by a ghost variable of related terms are related. -/
theorem wkG {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r r' : CTm T Γ ξ l P}
    (h : Sim r r') (A : S.Ty) : Sim (r.wkG (A := A)) r'.wkG := by
  rw [CTm.wkG_eq_subst, CTm.wkG_eq_subst]
  exact h.subst rfl

/-- **`r[v/x] ∼ r[w/x]`** when `v` and `w` are equal in every environment. -/
theorem subst₁ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l P)
    {v w : Tm S .pure ξ.ctx A} (h : ∀ γ : I.env Γ, I.val v.lg γ = I.val w.lg γ) :
    Sim (r.subst₁ v) (r.subst₁ w) :=
  (refl r).subst (funext fun γ => by
    show I.substEnv ((Subst.id Γ).cons v.lg) γ = I.substEnv ((Subst.id Γ).cons w.lg) γ
    rw [I.substEnv_cons, I.substEnv_cons, h])

end CTm.Sim

end Ref

end SSA.Interpreted
