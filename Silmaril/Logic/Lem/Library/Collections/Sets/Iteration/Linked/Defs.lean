module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms
public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Ordered
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Characteristic sets for the original linked iteration exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked

open Core Recursion.Iteration.Sets
open scoped Shallow
noncomputable section
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)

theorem carriers : Carriers (types isa) := (Recursion.Iteration.Sets.project isa).prepared.carriers
def view := carrier (carriers isa) δ
def transform := decoded (carriers isa) δ f

theorem subset_eq : (subset isa).apply δ dm = (carriers isa).subset δ := by
  cases isa <;> lem_rfl

theorem union_eq : (union isa).apply δ dm =
    ((carriers isa).executable (target isa) none .union).get rfl δ := by
  cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked
