module

public import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Proofs
open Core (Model TypeModel TyEnv Fragment)
variable {F : Fragment} {T : TypeModel} {n k d : Nat} {cs : List (Constraint k)} {Γ : Context n k d}
  {M : @Model (Vector.types T) F} {q : FullMap F}

private theorem flip (b : Expr F cs Γ .bool) (ν : Assignment k) (ok : Satisfies cs ν)
    (δ : TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    (negate b).eval M ν ok δ ρ = true ↔ ¬ b.eval M ν ok δ ρ = true := by
  change (if (show Bool from b.eval M ν ok δ ρ) then false else true) = true ↔ _
  cases b.eval M ν ok δ ρ <;> simp; rfl

theorem eval_bind (full : Faithful M q) (all : Bool) (a : Ty n k) (b : Expr F cs (Γ.push a) .bool)
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (bind q all a b).eval M ν ok δ ρ = true ↔
      holds all (fun x : Core.Val δ (a.erase ν) => b.eval M ν ok δ (ρ.push x)) := by
  let _ := Vector.types T
  have universal (y : Expr F cs (Γ.push a) .bool) :
      (bind q true a y).eval M ν ok δ ρ = true ↔ ∀ x, y.eval M ν ok δ (ρ.push x) = true :=
    Sugar.eval_all δ ρ ⟨q, full⟩ _
  cases all with
  | true => exact universal b
  | false =>
    change (negate (bind q true a (negate b))).eval M ν ok δ ρ = true ↔ ∃ x, b.eval M ν ok δ (ρ.push x) = true
    rw [flip, universal, Classical.not_forall]
    apply exists_congr
    intro x
    rw [flip b ν ok δ (ρ.push x), not_not]

end Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Proofs
