module

public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Subst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W)

/-- The map of environments denoted by a substitution. -/
def substEnv {Δ : Ctx S} : {Γ : Ctx S} → Subst Γ Δ → I.env Δ → I.env Γ
  | [], _, _ => PUnit.unit
  | _ :: _, σ, δ => (substEnv (fun _ x => σ (.s x)) δ, I.val (σ .z) δ)

theorem var_substEnv {Δ : Ctx S} : {Γ : Ctx S} → (σ : Subst Γ Δ) → (δ : I.env Δ) → {A : S.Ty} →
    (x : Var Γ A) → I.var x (I.substEnv σ δ) = I.val (σ x) δ
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, σ, δ, _, .s x => var_substEnv (fun _ x => σ (.s x)) δ x

theorem val_var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) (γ : I.env Γ) :
    I.val (.var x) γ = I.var x γ := by
  simp only [val]

theorem substEnv_smul {Γ Δ : Ctx S} (σ : Subst Γ Δ) (π : FinPerm 𝔸) (δ : I.env Δ) :
    I.substEnv σ (π • δ) = π • I.substEnv σ δ :=
  I.env_ext fun A x => by rw [var_substEnv, var_smul, var_substEnv, I.val_smul]

end ModelD16

variable {I : ModelD16 𝔸 S W}

/-- Substitution in an assertion. -/
def AssnD16.substS {Γ Δ : Ctx S} (P : AssnD16 I Γ) (σ : Subst Γ Δ) : AssnD16 I Δ :=
  P.map (I.substEnv σ) (I.substEnv_smul σ)

namespace RTmD16

/-- Substitute values for the value variables. -/
def subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → RTmD16 I Γ l P → Subst Γ Δ → RTmD16 I Δ l P
  | _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, .fst t, σ => .fst (t.subst σ)
  | _, _, _, _, .snd t, σ => .snd (t.subst σ)
  | _, _, _, _, .pair t s, σ => .pair (t.subst σ) (s.subst σ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, σ => .lam (r.subst σ.lift)
  | _, _, _, _, .fix s t, σ => .fix (s.subst σ) (t.subst σ)
  | _, _, _, _, .app t v, σ => .app (t.subst σ) (v.subst σ)
  | _, _, _, _, .let_ v r, σ => .let_ (v.subst σ) (r.subst σ.lift)
  | _, _, _, _, .op f v r, σ => .op f (v.subst σ) (r.subst σ.lift)
  | _, _, _, _, .letpair v r, σ => .letpair (v.subst σ) (r.subst σ.lift.lift)
  | _, _, _, _, .case v r₁ r₂, σ => .case (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | _, _, _, _, .abort v, σ => .abort (v.subst σ)
  | _, _, _, _, .slet t u, σ => .slet (t.subst σ) (u.subst σ)
  | _, _, _, _, .inhale A P r, σ => .inhale A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .exhale A P r, σ => .exhale A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .observe A P r, σ => .observe A (P.substS σ.lift) (r.subst σ.lift)
  | _, _, _, _, .new r, σ => .new (r.subst σ.lift)
  | _, _, _, _, .par r₁ r₂ r, σ => .par (r₁.subst σ) (r₂.subst σ) (r.subst σ.lift.lift)

/-- `e[v/x]` -/
abbrev subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (e : RTmD16 I (A :: Γ) l P)
    (v : Tm S .pure Γ A) : RTmD16 I Γ l P :=
  e.subst ((Subst.id Γ).cons v)

/-- `e[v/x, w/y]` -/
abbrev subst₂ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty} (e : RTmD16 I (B :: A :: Γ) l P)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) : RTmD16 I Γ l P :=
  e.subst (((Subst.id Γ).cons v).cons w)

/-- `e[h/x']` where `h` mentions a new newest variable. -/
abbrev substTop {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty} (e : RTmD16 I (A' :: Γ) l P)
    (h : Tm S .pure (A :: Γ) A') : RTmD16 I (A :: Γ) l P :=
  e.subst (Subst.wk.cons h)

/-! ### Substitution for the stoup -/

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`. -/
def ssubst : {Γ : Ctx S} → {l₀ l : S.LTy} → {P : S.CTy} → RTmD16 I Γ l P →
    RTmD16 I Γ l₀ (.lab l) → RTmD16 I Γ l₀ P
  | _, _, _, _, .stoup, θ => θ
  | _, _, _, _, .fst t, θ => .fst (t.ssubst θ)
  | _, _, _, _, .snd t, θ => .snd (t.ssubst θ)
  | _, _, _, _, .pair t s, θ => .pair (t.ssubst θ) (s.ssubst θ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, θ => .lam (r.ssubst θ.wk)
  | _, _, _, _, .fix s t, θ => .fix (s.ssubst θ) t
  | _, _, _, _, .app t v, θ => .app (t.ssubst θ) v
  | _, _, _, _, .let_ v r, θ => .let_ v (r.ssubst θ.wk)
  | _, _, _, _, .op f v r, θ => .op f v (r.ssubst θ.wk)
  | _, _, _, _, .letpair v r, θ => .letpair v (r.ssubst θ.wk.wk)
  | _, _, _, _, .case v r₁ r₂, θ => .case v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | _, _, _, _, .abort v, _ => .abort v
  | _, _, _, _, .slet t u, θ => .slet (t.ssubst θ) u
  | _, _, _, _, .inhale A P r, θ => .inhale A P (r.ssubst θ.wk)
  | _, _, _, _, .exhale A P r, θ => .exhale A P (r.ssubst θ.wk)
  | _, _, _, _, .observe A P r, θ => .observe A P (r.ssubst θ.wk)
  | _, _, _, _, .new r, θ => .new (r.ssubst θ.wk)
  | _, _, _, _, .par r₁ r₂ r, θ => .par r₁ r₂ (r.ssubst θ.wk.wk)

end RTmD16

end Ref

end SSA
