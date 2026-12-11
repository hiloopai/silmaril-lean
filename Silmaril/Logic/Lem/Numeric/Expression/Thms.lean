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

/-- The bounds on a slice and a position within it suffice for direct access. -/
theorem slice_index_bound {lo hi count w j : NumExpr k}
    (eqn : Entails cs (.eq (.add lo count) hi)) (fits : Entails cs (.le hi w))
    (lt : Entails cs (.le (.add j (.lit 1)) count)) :
    Entails cs (.le (.add (.add lo j) (.lit 1)) w) :=
  fun ν ok => (Pattern.sliceIndex (lo.eval ν) (count.eval ν)
    (Nat.le_trans (Nat.le_of_eq (eqn ν ok)) (fits ν ok)) ⟨j.eval ν, lt ν ok⟩).isLt

/-- In every realizing model, reading position `j` from a lowered
half-open slice gives the same value as reading `lo + j` directly. -/
theorem Expr.eval_index_slice (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    {lo hi count w j : NumExpr k} (xs : Expr F cs Γ (.vector a w))
    (eqn : Entails cs (.eq (.add lo count) hi)) (fits : Entails cs (.le hi w))
    (lt : Entails cs (.le (.add j (.lit 1)) count))
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) (ρ : @Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (((xs.slice lo hi count eqn fits).index j lt).lower D.hom V.hom ν ok).eval M δ ρ =
      ((xs.index (.add lo j) (slice_index_bound eqn fits lt)).lower D.hom V.hom ν ok).eval M δ ρ := by
  rw [eval_lower, eval_lower]
  rfl

end Silmaril.Logic.Lem.Numeric
