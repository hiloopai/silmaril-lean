module

public import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Quantifiers.Semantics

/-! # Quantifier truth at every admitted length and type assignment -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Quantifiers
open Core (Model TypeModel TyEnv Fragment)
variable {F : Fragment} {T : TypeModel} {n k d : Nat} {cs : List (Constraint k)} {Γ : Context n k d}
  {M : @Model (Vector.types T) F} {q : FullMap F}

/-- Witnesses and predicates range over the whole instantiated carrier at this assignment. -/
theorem eval_bind (full : Faithful M q) (all : Bool) (a : Ty n k) (b : Expr F cs (Γ.push a) .bool)
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (bind q all a b).eval M ν ok δ ρ = true ↔
      holds all (fun x : Core.Val δ (a.erase ν) => b.eval M ν ok δ (ρ.push x)) :=
  Proofs.eval_bind full all a b ν ok δ ρ

theorem eval_bind_eq (full : Faithful M q) (all : Bool) (a : Ty n k) (b : Expr F cs (Γ.push a) .bool)
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (bind q all a b).eval M ν ok δ ρ =
      truth all (fun x : Core.Val δ (a.erase ν) => b.eval M ν ok δ (ρ.push x)) :=
  Bool.eq_iff_iff.mpr ((eval_bind full all a b ν ok δ ρ).trans (truth_iff _ _).symm)

end Silmaril.Logic.Lem.Numeric.Source.Quantifiers
