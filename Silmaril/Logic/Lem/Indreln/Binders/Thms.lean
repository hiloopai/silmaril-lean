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

end Silmaril.Logic.Lem.Indreln.Binders
