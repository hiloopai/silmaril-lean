module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Subst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Subst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

noncomputable section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- Substitution in a formula in a context. -/
def FmlIn.subst {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) : FmlIn T Δ :=
  Q.map (I.substEnv σ) (I.substEnv_smul σ)

@[simp] theorem FmlIn.subst_at {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (Q.subst σ).at δ = Q.at (I.substEnv σ δ) := rfl

@[simp] theorem FmlIn.subst_lv {Γ Δ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) :
    (Q.subst σ).lv = Q.lv := rfl

namespace CTm

/-! ### Substitution of values -/

/-- Substitute values for the value variables. -/
def subst : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    CTm T Γ ξ l P → MSubst ξ ζ → CTm T Δ ζ l P
  | _, _, _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, _, _, .fst t, σ => .fst (t.subst σ)
  | _, _, _, _, _, _, .snd t, σ => .snd (t.subst σ)
  | _, _, _, _, _, _, .pair t s, σ => .pair (t.subst σ) (s.subst σ)
  | _, _, _, _, _, _, .top, _ => .top
  | _, _, _, _, _, _, .lam r, σ => .lam (r.subst σ.liftC)
  | _, _, _, _, _, _, .fix s t, σ => .fix (s.subst σ) (t.subst σ)
  | _, _, _, _, _, _, .app t v, σ => .app (t.subst σ) (v.subst σ.val)
  | _, _, _, _, _, _, .let_ v r, σ => .let_ (v.subst σ.val) (r.subst σ.liftC)
  | _, _, _, _, _, _, .op f v r, σ => .op f (v.subst σ.val) (r.subst σ.liftC)
  | _, _, _, _, _, _, .letpair v r, σ => .letpair (v.subst σ.val) (r.subst σ.liftC.liftC)
  | _, _, _, _, _, _, .case v r₁ r₂, σ =>
    .case (v.subst σ.val) (r₁.subst σ.liftC) (r₂.subst σ.liftC)
  | _, _, _, _, _, _, .abort v, σ => .abort (v.subst σ.val)
  | _, _, _, _, _, _, .slet t u, σ => .slet (t.subst σ) (u.subst σ)
  | _, _, _, _, _, _, .observe A P r, σ => .observe A (P.substS σ.all.lift) (r.subst σ.liftG)
  | _, _, _, _, _, _, .fork P Q c r, σ =>
    .fork (P.subst σ.all) (Q.subst σ.all) (c.subst σ) (r.subst σ.liftC)
  | _, _, _, _, _, _, .join v r, σ => .join (v.subst σ.val) (r.subst σ)
  | _, _, _, _, _, _, .detach v r, σ => .detach (v.subst σ.val) (r.subst σ)
  | _, _, _, _, _, _, .newlock R r, σ => .newlock (R.subst σ.all) (r.subst σ.liftC)
  | _, _, _, _, _, _, .acquire v r, σ => .acquire (v.subst σ.val) (r.subst σ)
  | _, _, _, _, _, _, .release v r, σ => .release (v.subst σ.val) (r.subst σ)
  | _, _, _, _, _, _, .destroy v r, σ => .destroy (v.subst σ.val) (r.subst σ)

/-- `e[v/x]` -/
abbrev subst₁ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : CTm T (A :: Γ) ξ.c l P)
    (v : Tm S .pure ξ.ctx A) : CTm T Γ ξ l P :=
  e.subst (MSubst.one v)

/-- `e[v/x, w/y]` -/
abbrev subst₂ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (e : CTm T (B :: A :: Γ) ξ.c.c l P)
    (v : Tm S .pure ξ.ctx A) (w : Tm S .pure ξ.ctx B) : CTm T Γ ξ l P :=
  e.subst ((MSubst.one v).consC w)

/-- `e[h/x']` where `h` mentions a new newest variable. -/
abbrev substTop {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (e : CTm T (A' :: Γ) ξ.c l P)
    (h : Tm S .pure (A :: ξ.ctx) A') : CTm T (A :: Γ) ξ.c l P :=
  e.subst (MSubst.wkC9BA.consC h)

/-- `e[t/‖y‖]`: a logical term for a ghost variable.  The values of `e` do not have `y`. -/
def gsubst₁ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : CTm T (A :: Γ) ξ.g l P) (t : Tm S .pure Γ A) : CTm T Γ ξ l P :=
  e.subst (MSubst.gone t)

/-! ### Substitution for the stoup -/

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`.  The child of a `fork` has
its own stoup and is not changed. -/
def ssubst : {Γ : Ctx S} → {ξ : Comp Γ} → {l₀ l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P →
    CTm T Γ ξ l₀ (.lab l) → CTm T Γ ξ l₀ P
  | _, _, _, _, _, .stoup, θ => θ
  | _, _, _, _, _, .fst t, θ => .fst (t.ssubst θ)
  | _, _, _, _, _, .snd t, θ => .snd (t.ssubst θ)
  | _, _, _, _, _, .pair t s, θ => .pair (t.ssubst θ) (s.ssubst θ)
  | _, _, _, _, _, .top, _ => .top
  | _, _, _, _, _, .lam r, θ => .lam (r.ssubst θ.wk)
  | _, _, _, _, _, .fix s t, θ => .fix (s.ssubst θ) t
  | _, _, _, _, _, .app t v, θ => .app (t.ssubst θ) v
  | _, _, _, _, _, .let_ v r, θ => .let_ v (r.ssubst θ.wk)
  | _, _, _, _, _, .op f v r, θ => .op f v (r.ssubst θ.wk)
  | _, _, _, _, _, .letpair v r, θ => .letpair v (r.ssubst θ.wk.wk)
  | _, _, _, _, _, .case v r₁ r₂, θ => .case v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | _, _, _, _, _, .abort v, _ => .abort v
  | _, _, _, _, _, .slet t u, θ => .slet (t.ssubst θ) u
  | _, _, _, _, _, .observe A P r, θ => .observe A P (r.ssubst θ.wkG)
  | _, _, _, _, _, .fork P Q c r, θ => .fork P Q c (r.ssubst θ.wk)
  | _, _, _, _, _, .join v r, θ => .join v (r.ssubst θ)
  | _, _, _, _, _, .detach v r, θ => .detach v (r.ssubst θ)
  | _, _, _, _, _, .newlock R r, θ => .newlock R (r.ssubst θ.wk)
  | _, _, _, _, _, .acquire v r, θ => .acquire v (r.ssubst θ)
  | _, _, _, _, _, .release v r, θ => .release v (r.ssubst θ)
  | _, _, _, _, _, .destroy v r, θ => .destroy v (r.ssubst θ)

end CTm

end Ref

end SSA.Designated
