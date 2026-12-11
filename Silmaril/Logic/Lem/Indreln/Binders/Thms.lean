module

public import Silmaril.Logic.Lem.Indreln.Binders.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Binders

/-! # Interpretation of type-preserving Core renamings -/

public section
namespace Silmaril.Logic.Lem.Indreln.Binders
open Core

theorem eval_rename {T : TypeModel} {F : Fragment} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    {a : Ty n} (M : Model F) (δ : TyEnv n) (t : Term F Γ a) (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (rename r t).eval M δ ρ = t.eval M δ (r.pull ρ) :=
  Proofs.eval_rename M δ t r ρ

/-- Binding a telescope leaves the enclosing environment unchanged. -/
theorem pull_outer {T : TypeModel} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    (δ : TyEnv n) (ρ : Env δ Γ) (xs : Env δ Δ) :
    (outer Γ Δ).pull (extend ρ xs) = ρ :=
  Proofs.pull_outer δ ρ xs

/-- Reading the newly bound telescope recovers the arguments in source order. -/
theorem pull_inner {T : TypeModel} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    (δ : TyEnv n) (ρ : Env δ Γ) (xs : Env δ Δ) :
    (inner Γ Δ).pull (extend ρ xs) = xs :=
  Proofs.pull_inner δ ρ xs

end Silmaril.Logic.Lem.Indreln.Binders
