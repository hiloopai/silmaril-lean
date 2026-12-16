module

public import Silmaril.SSA.IndexedConcurrent.Defs
public import Silmaril.SSA.IndexedKrishnaswami.Substitution

/-!
# Capture-avoiding substitution on raw indexed terms

Adapted from Neel Krishnaswami's `lean/SSA/{Ref,Conc}/Subst.lean`.
Value binders lift the substitution. Stoup substitution stops under a
shadowing binder. The indexed nodes retain their spelling.
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RControl

def subst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    RControl d I Γ L P → RControl d I Ξ L P
  | .stoup => .stoup
  | .lam t => .lam (t.subst σ.lift)
  | .fix t u => .fix (t.subst σ) (u.subst σ)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .op f v t => .op f (v.subst σ) (t.subst σ.lift)
  | .letpair v t => .letpair (v.subst σ) (t.subst σ.lift.lift)
  | .slet t u => .slet (t.subst σ) (u.subst σ)
  | .tuple s A xs => .tuple s A (fun i => (xs i).subst σ)
  | .get s A i t => .get s A i (t.subst σ)
  | .cases s A v k => .cases s A (v.subst σ) (fun i => (k i).subst σ.lift)
  | .inhale A P r => .inhale A (P.substS σ.lift) (r.subst σ.lift)
  | .exhale A P r => .exhale A (P.substS σ.lift) (r.subst σ.lift)
  | .observe A P r => .observe A (P.substS σ.lift) (r.subst σ.lift)
  | .new r => .new (r.subst σ.lift)
  | .par r₁ r₂ r => .par (r₁.subst σ) (r₂.subst σ) (r.subst σ.lift.lift)

def ren {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy} (t : RControl d I Γ l p) (ρ : Ren Γ Δ) :
    RControl d I Δ l p :=
  t.subst (Subst.ofRen ρ)

def wk {Γ : Ctx S} {l : S.LTy} {p : S.CTy} {a : S.Ty} (t : RControl d I Γ l p) :
    RControl d I (a :: Γ) l p :=
  t.ren Ren.wk

def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} :
    RControl d I Γ L P → RControl d I Γ L₀ (.lab L) → RControl d I Γ L₀ P
  | .stoup, t => t
  | .lam r, t => .lam (r.ssubst t.wk)
  | .fix s u, t => .fix (s.ssubst t) u
  | .app s v, t => .app (s.ssubst t) v
  | .let_ v r, t => .let_ v (r.ssubst t.wk)
  | .op f v r, t => .op f v (r.ssubst t.wk)
  | .letpair v r, t => .letpair v (r.ssubst t.wk.wk)
  | .slet s u, t => .slet (s.ssubst t) u
  | .tuple f A xs, t => .tuple f A (fun i => (xs i).ssubst t)
  | .get f A i u, t => .get f A i (u.ssubst t)
  | .cases f A v k, t => .cases f A v (fun i => (k i).ssubst t.wk)
  | .inhale A P r, θ => .inhale A P (r.ssubst θ.wk)
  | .exhale A P r, θ => .exhale A P (r.ssubst θ.wk)
  | .observe A P r, θ => .observe A P (r.ssubst θ.wk)
  | .new r, θ => .new (r.ssubst θ.wk)
  | .par r₁ r₂ r, θ => .par r₁ r₂ (r.ssubst θ.wk.wk)

end RControl

namespace CControl

def subst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    CControl d T Γ L P → CControl d T Ξ L P
  | .stoup => .stoup
  | .lam t => .lam (t.subst σ.lift)
  | .fix t u => .fix (t.subst σ) (u.subst σ)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .op f v t => .op f (v.subst σ) (t.subst σ.lift)
  | .letpair v t => .letpair (v.subst σ) (t.subst σ.lift.lift)
  | .slet t u => .slet (t.subst σ) (u.subst σ)
  | .tuple s A xs => .tuple s A (fun i => (xs i).subst σ)
  | .get s A i t => .get s A i (t.subst σ)
  | .cases s A v k => .cases s A (v.subst σ) (fun i => (k i).subst σ.lift)
  | .inhale A P r => .inhale A (P.substS σ.lift) (r.subst σ.lift)
  | .exhale A P r => .exhale A (P.substS σ.lift) (r.subst σ.lift)
  | .observe A P r => .observe A (P.substS σ.lift) (r.subst σ.lift)
  | .new r => .new (r.subst σ.lift)
  | .fork P Q c r => .fork (P.subst σ) (Q.subst σ) (c.subst σ) (r.subst σ.lift)
  | .join v r => .join (v.subst σ) (r.subst σ)
  | .detach v r => .detach (v.subst σ) (r.subst σ)
  | .newlock R r => .newlock (R.subst σ) (r.subst σ.lift)
  | .acquire v r => .acquire (v.subst σ) (r.subst σ)
  | .release v r => .release (v.subst σ) (r.subst σ)
  | .destroy v r => .destroy (v.subst σ) (r.subst σ)

def ren {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy} (t : CControl d T Γ l p) (ρ : Ren Γ Δ) :
    CControl d T Δ l p :=
  t.subst (Subst.ofRen ρ)

def wk {Γ : Ctx S} {l : S.LTy} {p : S.CTy} {a : S.Ty} (t : CControl d T Γ l p) :
    CControl d T (a :: Γ) l p :=
  t.ren Ren.wk

def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} :
    CControl d T Γ L P → CControl d T Γ L₀ (.lab L) → CControl d T Γ L₀ P
  | .stoup, t => t
  | .lam r, t => .lam (r.ssubst t.wk)
  | .fix s u, t => .fix (s.ssubst t) u
  | .app s v, t => .app (s.ssubst t) v
  | .let_ v r, t => .let_ v (r.ssubst t.wk)
  | .op f v r, t => .op f v (r.ssubst t.wk)
  | .letpair v r, t => .letpair v (r.ssubst t.wk.wk)
  | .slet s u, t => .slet (s.ssubst t) u
  | .tuple f A xs, t => .tuple f A (fun i => (xs i).ssubst t)
  | .get f A i u, t => .get f A i (u.ssubst t)
  | .cases f A v k, t => .cases f A v (fun i => (k i).ssubst t.wk)
  | .inhale A P r, θ => .inhale A P (r.ssubst θ.wk)
  | .exhale A P r, θ => .exhale A P (r.ssubst θ.wk)
  | .observe A P r, θ => .observe A P (r.ssubst θ.wk)
  | .new r, θ => .new (r.ssubst θ.wk)
  | .fork P Q c r, θ => .fork P Q c (r.ssubst θ.wk)
  | .join v r, θ => .join v (r.ssubst θ)
  | .detach v r, θ => .detach v (r.ssubst θ)
  | .newlock R r, θ => .newlock R (r.ssubst θ.wk)
  | .acquire v r, θ => .acquire v (r.ssubst θ)
  | .release v r, θ => .release v (r.ssubst θ)
  | .destroy v r, θ => .destroy v (r.ssubst θ)

end CControl

end SSA.Indexed
