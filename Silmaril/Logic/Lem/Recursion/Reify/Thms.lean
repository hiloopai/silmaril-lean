module

public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
public import Silmaril.Logic.Lem.Recursion.Reify.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Reify

public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d}
  {b : Ty n} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

/-- Reification preserves one unfolding for every interpretation of the
recursive symbols, independently of termination or any equations. -/
theorem Reifies.eval (h : Reifies F S t r) (N : Model (F.sum S.fragment)) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval N δ ρ = r.run (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) ρ :=
  Proofs.reifies_eval h N δ ρ

theorem Reifies.eval_lower (h : Reifies F S t r) (N : Model (F.sum S.fragment)) (δ : TyEnv n)
    (ρ : Env δ Γ) : r.lower.eval (N.sum builtinModel) δ ρ = t.eval N δ ρ :=
  (r.eval_lower N δ ρ).trans (h.eval N δ ρ).symm

end Silmaril.Logic.Lem.Recursion
