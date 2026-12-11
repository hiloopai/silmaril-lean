module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The subset, union and default of the two literal Standard links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool)

theorem carriers : Library.Collections.Carriers (types isa) := (project isa).prepared.carriers

theorem subset_value : (subset isa).apply δ dm = (carriers isa).subset δ := by
  cases isa <;> lem_rfl

theorem union_value : (union isa).apply δ dm = ((carriers isa).executable (target isa) none .union).get rfl δ := by
  cases isa <;> lem_rfl

theorem fallback_eq : fallback isa δ = ((carriers isa).executable (target isa) none .empty).get rfl δ := by
  cases isa <;> lem_rfl

open Library.Collections.Sets.Iteration (carrier decoded bounded complete)

abbrev elements : Carrier isa δ ≃ Set (δ 0).carrier := carrier (carriers isa) δ
abbrev transform (f : Carrier isa δ → Carrier isa δ) : Set (δ 0).carrier → Set (δ 0).carrier :=
  decoded (carriers isa) δ f

/-- Bring the independent set iterations back to the Core types of the named symbols. -/
def mathematical : (k : Kind) → @Val _ (types isa) δ (.arr .bool (k.type state))
  | .bounded => fun _ n f x => (elements isa δ).symm (bounded (transform isa δ f) n (elements isa δ x))
  | .unbounded => fun _ f x => (elements isa δ).symm (complete (transform isa δ f) ∅ (elements isa δ x))

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets
