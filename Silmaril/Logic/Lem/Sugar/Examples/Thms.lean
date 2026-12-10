module

public import Silmaril.Logic.Lem.Sugar.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Sugar.Examples

/-! # Successful source lowering on an infinite domain -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples
attribute [local instance] Core.TypeModel.unit

/-- Parsing and checking succeed, and every natural belongs to the resulting set. -/
theorem unbounded :
    ∃ t, logicalTerm "{x | forall x | true}" (setTy .nat) = .ok t ∧
      ∀ y : Nat, t.value logicalModel Fin.elim0 y = true :=
  Proofs.unbounded

end Silmaril.Logic.Lem.Sugar.Examples
