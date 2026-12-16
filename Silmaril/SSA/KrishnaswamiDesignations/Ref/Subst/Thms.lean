module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Subst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Subst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Subst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

theorem substEnv_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (δ : I.env Δ) (a : I.ty A) :
    I.substEnv (σ.lift (A := A)) ((δ, a) : I.env (A :: Δ)) = (I.substEnv σ δ, a) :=
  proof_substEnv_lift I σ δ a

theorem substEnv_id {Γ : Ctx S} (γ : I.env Γ) : I.substEnv (Subst.id Γ) γ = γ :=
  I.env_ext fun A x => by
    rw [var_substEnv]
    exact I.val_var x γ

theorem substEnv_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A)
    (δ : I.env Δ) : I.substEnv (σ.cons v) δ = (I.substEnv σ δ, I.val v δ) := rfl

theorem substEnv_wk {Γ : Ctx S} {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.substEnv (Subst.wk (A := A)) ((γ, a) : I.env (A :: Γ)) = γ :=
  proof_substEnv_wk I γ a

theorem substEnv_wk₂ {Γ : Ctx S} {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    I.substEnv (Subst.wk₂ (A := A) (B := B)) (((γ, a), b) : I.env (B :: A :: Γ)) = γ :=
  proof_substEnv_wk₂ I γ a b

theorem val_subst : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → I.val (v.subst σ) δ = I.val v (I.substEnv σ δ) :=
  @proof_val_subst 𝔸 _ _ S 𝒟 W _ I

end Interpretation

variable {I : Interpretation 𝔸 𝒟 W}

namespace RTm

theorem fam_substS {Γ Δ : Ctx S} {A : S.Ty} (P : Assn I (A :: Γ)) (σ : Subst Γ Δ)
    (δ : I.env Δ) : (P.substS σ.lift).fam δ = P.fam (I.substEnv σ δ) :=
  proof_fam_substS P σ δ

variable {I : Model 𝔸 𝒟 W}

/-- Theory 2.5 (c): the denotation of a substituted term. -/
theorem den_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (σ : Subst Γ Δ) → (δ : I.env Δ) → (t.subst σ).den δ = t.den (I.substEnv σ δ) :=
  @proof_den_subst 𝔸 _ _ S 𝒟 W _ I

theorem den_subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (e : RTm I♭ (A :: Γ) l P)
    (v : Tm S .pure Γ A) (γ : I.env Γ) : (e.subst₁ v).den γ = e.den (γ, I.val v γ) := by
  rw [subst₁, den_subst, I.substEnv_cons, I.substEnv_id]

theorem den_subst₂ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (e : RTm I♭ (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (e.subst₂ v w).den γ = e.den ((γ, I.val v γ), I.val w γ) := by
  rw [subst₂, den_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]

theorem den_substTop {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (e : RTm I♭ (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (γ : I.env Γ) (a : I.ty A) :
    (e.substTop h).den ((γ, a) : I.env (A :: Γ)) = e.den (γ, I.val h (γ, a)) := by
  rw [substTop, den_subst, I.substEnv_cons, I.substEnv_wk]

/-- Theory 2.5 (d): substitution for the stoup is composition. -/
theorem den_ssubst : {Γ : Ctx S} → {l₀ l : S.LTy} → {P : S.CTy} → (u : RTm I♭ Γ l P) →
    (θ : RTm I♭ Γ l₀ (.lab l)) → (γ : I.env Γ) → (u.ssubst θ).den γ = (RTm.slet θ u).den γ :=
  @proof_den_ssubst 𝔸 _ _ S 𝒟 W _ I

end RTm

end Ref

end SSA.Designated
