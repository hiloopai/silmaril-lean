module

public import Silmaril.Logic.Lem.Numeric.Expression.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Expression

/-! # Semantics of specialization and lowering into an ambient Core model -/

public section
namespace Silmaril.Logic.Lem.Numeric

open Core (Fragment TypeModel TyEnv Env Model NumExpr)

variable {T : TypeModel} {F : Fragment} {M : @Model (Vector.types T) F} {k n d : Nat}
  {cs : List (Constraint k)} {Γ : Context n k d} {a : Ty n k}

/-- In particular, reversed endpoints cannot be admitted by truncated subtraction. -/
theorem slice_bounds {lo hi count w : NumExpr k} (eqn : Entails cs (.eq (.add lo count) hi))
    (fits : Entails cs (.le hi w)) (ν : Assignment k) (ok : Satisfies cs ν) :
    lo.eval ν ≤ hi.eval ν ∧ hi.eval ν ≤ w.eval ν ∧ count.eval ν = hi.eval ν - lo.eval ν := by
  have h : lo.eval ν + count.eval ν = hi.eval ν := eqn ν ok
  exact ⟨by omega, fits ν ok, by omega⟩

theorem Expr.eval_lower (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (e : Expr F cs Γ a) (ν : Assignment k) (ok : Satisfies cs ν)
    (δ : TyEnv n) (ρ : @Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (e.lower D.hom V.hom ν ok).eval M δ ρ = e.eval M ν ok δ ρ :=
  Proofs.eval_lower D V e ν ok δ ρ

end Silmaril.Logic.Lem.Numeric
