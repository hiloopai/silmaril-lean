module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Rank

public section
namespace Silmaril.Cerberus.Bmc.Cat.Matrix

/-- Unassigned ranks off the edge support are irrelevant. A live cycle would
strictly increase the rank from its starting vertex back to itself. -/
theorem noCycle_of_partialRank {n : Nat} (m : Matrix n) (rank : Fin n → Option Int)
    (step : ∀ a b, m.Holds a b → ∃ x y, rank a = some x ∧ rank b = some y ∧ x < y)
    (a : Fin n) : ¬ Relation.TransGen m.Holds a a :=
  Proofs.Cerberus.Bmc.Cat.Closure.Rank.noCycle_of_partialRank m rank step a

end Silmaril.Cerberus.Bmc.Cat.Matrix
