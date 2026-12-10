module

public import Silmaril.Logic.Lem.Sugar.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms
public import Silmaril.Logic.Lem.Sugar.Sets.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
public import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Lower

/-! # Exact results in Core and the induced sorted HOL model -/

public section
namespace Silmaril.Logic.Lem.Sugar.Expr
open Core Pattern Core.ToHOL

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat} {l : Locals n} {b : Ty n}
  (L : Library M) (δ : TyEnv n) (e : Expr M l b) (ρ : Env δ l.ctx)

/-- Equality of the entire value, including order and multiplicity for lists. -/
theorem lower_iff (v : Val δ b) : (e.lower L).eval M δ ρ = v ↔ e.Denotes δ ρ v :=
  Proofs.lower_iff L δ e ρ v

/-- Only unambiguous elaborations can be reconstructed after type erasure. -/
theorem recheck_iff :
    Inference.check l.ctx (Inference.forget (e.lower L).erase) b = some (e.lower L) ↔
      Inference.Unambiguous l.ctx (Inference.forget (e.lower L).erase) b := by
  rw [Inference.check_eq_some_iff]
  simp

theorem hol_eval_iff (free : @HOL.FreeEnv _ (families F δ))
    (z : @HOL.DenoteTy _ (families F δ) (ty F b)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F l.ctx) free (env F δ ρ)
      (term (e.lower L).erase) (ty F b) z ↔
        ∃ v, e.Denotes δ ρ v ∧ z = encode F δ b v := by
  simp only [Core.ToHOL.eval_iff, ← lower_iff L δ e ρ, exists_eq_left']

end Silmaril.Logic.Lem.Sugar.Expr
