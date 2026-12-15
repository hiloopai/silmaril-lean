module

public import Silmaril.SSA.Krishnaswami.Conc.Subst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Subst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Subst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

namespace CTm

/-- `⟦r[σ]⟧_δ = ⟦r⟧_(⟦σ⟧_δ)`: the denotation of a substituted term is the denotation at the
substituted environment. -/
theorem den_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ l P) →
    (σ : Subst Γ Δ) → (δ : I.env Δ) → (t.subst σ).den δ = t.den (I.substEnv σ δ) :=
  @proof_den_subst 𝔸 _ _ S W _ I T

theorem den_subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (e : CTm T (A :: Γ) l P)
    (v : Tm S .pure Γ A) (γ : I.env Γ) : (e.subst₁ v).den γ = e.den (γ, I.val v γ) := by
  rw [subst₁, den_subst, I.substEnv_cons, I.substEnv_id]

theorem den_subst₂ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (e : CTm T (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (e.subst₂ v w).den γ = e.den ((γ, I.val v γ), I.val w γ) := by
  rw [subst₂, den_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]

theorem den_substTop {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (e : CTm T (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (γ : I.env Γ) (a : I.ty A) :
    (e.substTop h).den ((γ, a) : I.env (A :: Γ)) = e.den (γ, I.val h (γ, a)) := by
  rw [substTop, den_subst, I.substEnv_cons, I.substEnv_wk]

/-- `⟦u[θ/k]⟧_γ = ⟦u⟧_γ ; ⟦θ⟧_γ`: substitution for the stoup is composition. -/
theorem den_ssubst : {Γ : Ctx S} → {l₀ l : S.LTy} → {P : S.CTy} → (u : CTm T Γ l P) →
    (θ : CTm T Γ l₀ (.lab l)) → (γ : I.env Γ) → (u.ssubst θ).den γ = (CTm.slet θ u).den γ :=
  @proof_den_ssubst 𝔸 _ _ S W _ I T

/-- Substitution for the stoup in a label term, at an exit. -/
theorem den_ssubst_lab {Γ : Ctx S} {l₀ l m : S.LTy} (t : CTm T Γ l (.lab m))
    (θ : CTm T Γ l₀ (.lab l)) (γ : I.env Γ) (e : I.lab m) :
    (t.ssubst θ).den γ e = Tree.bind (t.den γ e) (θ.den γ) := by
  rw [den_ssubst]
  rfl

/-- Substitution for the stoup in a region. -/
theorem den_ssubst_reg {Γ : Ctx S} {l₀ l : S.LTy} (r : CTm T Γ l .reg)
    (θ : CTm T Γ l₀ (.lab l)) (γ : I.env Γ) :
    (r.ssubst θ).den γ = Tree.bind (r.den γ) (θ.den γ) := by
  rw [den_ssubst]
  rfl

end CTm

end Ref

end SSA
