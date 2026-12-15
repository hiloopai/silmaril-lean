module

public import Silmaril.SSA.IndexedKrishnaswami.Retract

/-! # Substitution under indexed and native binders

Neel Krishnaswami's pure substitutions act on the raw trees. Only the
inserted terms are quoted. The forms of all surrounding nodes are retained.
-/

@[expose] public section

namespace SSA.Indexed

open SSA.EEC (VTy Stoup)

variable {S : Sig} {d : Dialect}

/-- Substitute arbitrary indexed pure terms by expanding their images first. -/
def substitution {Γ Ξ : Ctx S} (v : ∀ {A}, Var Γ A → Expr d S .pure Ξ A) : Subst Γ Ξ :=
  fun _ x => (v x).expand

def EEC.substitution {Γ Ξ : SSA.EEC.Ctx S}
    (v : ∀ {A}, SSA.EEC.Var Γ A → Value d S Ξ A) : SSA.EEC.Subst Γ Ξ :=
  fun _ x => (v x).expand

def Expr.subst {ε : Eff} {Γ : Ctx S} {A : S.Ty} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    Expr d S ε Γ A → Expr d S ε Ξ A
  | .var x => Expr.quote d (σ x).up
  | .pop p t => .pop p (t.subst σ)
  | .eop f t => .eop f (t.subst σ)
  | .let_ t u => .let_ (t.subst σ) (u.subst σ.lift)
  | .letpair t u => .letpair (t.subst σ) (u.subst σ.lift.lift)
  | .iter t u => .iter (t.subst σ) (u.subst σ.lift)
  | .tuple s A xs => .tuple s A (fun i => (xs i).subst σ)
  | .get s A i t => .get s A i (t.subst σ)
  | .tag s A i t => .tag s A i (t.subst σ)
  | .cases s A v k => .cases s A (v.subst σ) (fun i => (k i).subst σ.lift)

def Control.subst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    Control d S Γ L P → Control d S Ξ L P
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

mutual
def Value.subst {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    Value d S Γ A → Value d S Ξ A
  | .var x => Value.quote d (σ x)
  | .pop p v => .pop p (v.subst σ)
  | .llam t => .llam (t.subst σ)
  | .let_ v w => .let_ (v.subst σ) (w.subst σ.lift)
  | .letpair v w => .letpair (v.subst σ) (w.subst σ.lift.lift)
  | .tuple s A xs => .tuple s A (fun i => (xs i).subst σ)
  | .get s A i t => .get s A i (t.subst σ)
  | .tag s A i t => .tag s A i (t.subst σ)
  | .cases s A v k => .cases s A (v.subst σ) (fun i => (k i).subst σ.lift)

def Comp.subst {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base}
    {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    Comp d S Γ Δ P → Comp d S Ξ Δ P
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .letpair v t => .letpair (v.subst σ) (t.subst σ.lift.lift)
  | .stoup => .stoup
  | .lapp v t => .lapp (v.subst σ) (t.subst σ)
  | .slet t u => .slet (t.subst σ) (u.subst σ)
  | .star => .star
  | .letstar t u => .letstar (t.subst σ) (u.subst σ)
  | .tens v t => .tens (v.subst σ) (t.subst σ)
  | .lettens t u => .lettens (t.subst σ) (u.subst σ.lift)
  | .lam t => .lam (t.subst σ.lift)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .opd f v => .opd f (v.subst σ)
  | .opl f v t => .opl f (v.subst σ) (t.subst σ)
  | .iter t u => .iter (t.subst σ) (u.subst σ)
  | .fix t u => .fix (t.subst σ) (u.subst σ)
  | .tuple s A xs => .tuple s A (fun i => (xs i).subst σ)
  | .get s A i t => .get s A i (t.subst σ)
  | .tag s A i t => .tag s A i (t.subst σ)
  | .cases s A v k => .cases s A (v.subst σ) (fun i => (k i).subst σ.lift)
  | .matchSum s A v k => .matchSum s A (v.subst σ) (fun i => (k i).subst σ)

end

end SSA.Indexed
