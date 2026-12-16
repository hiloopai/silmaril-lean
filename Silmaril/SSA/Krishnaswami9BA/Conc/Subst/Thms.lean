module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Subst.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Subst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Subst.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

/-- `⟦r[σ]⟧_δ = ⟦r⟧_(⟦σ⟧_δ)`: the denotation of a substituted term is the denotation at the
substituted environment. -/
theorem den_subst : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm9BA T Γ ξ l P) →
    (σ : MSubst ξ ζ) → (δ : I.env Δ) → (t.subst σ).den δ = t.den (I.substEnv σ.all δ) :=
  @proof_den_subst 𝔸 _ _ S W _ I T

theorem den_gsubst₁ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : CTm9BA T (A :: Γ) ξ.g l P) (t : Tm S .pure Γ A) (γ : I.env Γ) :
    (e.gsubst₁ t).den γ = e.den (γ, I.val t γ) := by
  rw [gsubst₁, den_subst, MSubst.consG_all, I.substEnv_cons, MSubst.id_all, I.substEnv_id]

theorem den_subst₁ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : CTm9BA T (A :: Γ) ξ.c l P)
    (v : Tm S .pure ξ.ctx A) (γ : I.env Γ) : (e.subst₁ v).den γ = e.den (γ, I.val v.lg γ) := by
  erw [subst₁, den_subst, I.substEnv_cons, MSubst.id_all, I.substEnv_id]

theorem den_subst₂ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (e : CTm9BA T (B :: A :: Γ) ξ.c.c l P) (v : Tm S .pure ξ.ctx A) (w : Tm S .pure ξ.ctx B)
    (γ : I.env Γ) :
    (e.subst₂ v w).den γ = e.den ((γ, I.val v.lg γ), I.val w.lg γ) := by
  erw [subst₂, den_subst, I.substEnv_cons, I.substEnv_cons, MSubst.id_all, I.substEnv_id]

theorem den_substTop {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (e : CTm9BA T (A' :: Γ) ξ.c l P) (h : Tm S .pure (A :: ξ.ctx) A') (γ : I.env Γ) (a : I.ty A) :
    (e.substTop h).den ((γ, a) : I.env (A :: Γ)) = e.den (γ, I.val (Tm.lg (c := ξ.c) h) (γ, a)) :=
    by
  erw [substTop, den_subst, I.substEnv_cons, I.substEnv_wk]

/-- `⟦u[θ/k]⟧_γ = ⟦u⟧_γ ; ⟦θ⟧_γ`: substitution for the stoup is composition. -/
theorem den_ssubst : {Γ : Ctx S} → {ξ : Comp Γ} → {l₀ l : S.LTy} → {P : S.CTy} →
    (u : CTm9BA T Γ ξ l P) →
    (θ : CTm9BA T Γ ξ l₀ (.lab l)) → (γ : I.env Γ) → (u.ssubst θ).den γ = (CTm9BA.slet θ u).den γ :=
  @proof_den_ssubst 𝔸 _ _ S W _ I T

/-- Substitution for the stoup in a label term, at an exit. -/
theorem den_ssubst_lab {Γ : Ctx S} {ξ : Comp Γ} {l₀ l m : S.LTy} (t : CTm9BA T Γ ξ l (.lab m))
    (θ : CTm9BA T Γ ξ l₀ (.lab l)) (γ : I.env Γ) (e : I.lab m) :
    (t.ssubst θ).den γ e = Tree.bind (t.den γ e) (θ.den γ) := by
  rw [den_ssubst]
  rfl

/-- Substitution for the stoup in a region. -/
theorem den_ssubst_reg {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} (r : CTm9BA T Γ ξ l .reg)
    (θ : CTm9BA T Γ ξ l₀ (.lab l)) (γ : I.env Γ) :
    (r.ssubst θ).den γ = Tree.bind (r.den γ) (θ.den γ) := by
  rw [den_ssubst]
  rfl

end CTm9BA

end Ref

end SSA
