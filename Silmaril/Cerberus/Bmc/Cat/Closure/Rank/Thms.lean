module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
public import Silmaril.Cerberus.Bmc.Cat.Closure.Rank.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Rank

public section
namespace Silmaril.Cerberus.Bmc.Cat.Matrix

/-- Unassigned ranks off the edge support are irrelevant. A live cycle would
strictly increase the rank from its starting vertex back to itself. -/
theorem noCycle_of_partialRank {n : Nat} (m : Matrix n) (rank : Fin n → Option Int)
    (step : ∀ a b, m.Holds a b → ∃ x y, rank a = some x ∧ rank b = some y ∧ x < y)
    (a : Fin n) : ¬ Relation.TransGen m.Holds a a :=
  Proofs.Cerberus.Bmc.Cat.Closure.Rank.noCycle_of_partialRank m rank step a

theorem predecessorRank_strict {n : Nat} (m : Matrix n)
    (acyclic : ∀ a, ¬ Relation.TransGen m.Holds a a) {a b : Fin n} (edge : m.Holds a b) :
    m.predecessorRank a < m.predecessorRank b :=
  Proofs.Cerberus.Bmc.Cat.Closure.Rank.predecessorRank_strict m acyclic edge

end Silmaril.Cerberus.Bmc.Cat.Matrix
