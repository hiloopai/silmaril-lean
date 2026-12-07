module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Rank

open Silmaril.Cerberus.Bmc.Cat

/-- Unassigned ranks off the edge support are irrelevant. A live cycle would
strictly increase the rank from its starting vertex back to itself. -/
theorem noCycle_of_partialRank {n : Nat} (m : Matrix n) (rank : Fin n → Option Int)
    (step : ∀ a b, m.Holds a b → ∃ x y, rank a = some x ∧ rank b = some y ∧ x < y)
    (a : Fin n) : ¬ Relation.TransGen m.Holds a a := by
  intro cycle
  have increase {i j} (path : Relation.TransGen m.Holds i j) :
      ∃ x y, rank i = some x ∧ rank j = some y ∧ x < y := by
    induction path with
    | single h => exact step _ _ h
    | tail _ h ih =>
      obtain ⟨x,y,hx,hy,hxy⟩ := ih
      obtain ⟨y',z,hy',hz,hyz⟩ := step _ _ h
      have he : y = y' := Option.some.inj (hy.symm.trans hy')
      exact ⟨x,z,hx,hz,Int.lt_trans hxy (he ▸ hyz)⟩
  obtain ⟨x,y,hx,hy,hlt⟩ := increase cycle
  cases Option.some.inj (hx.symm.trans hy)
  exact Int.lt_irrefl _ hlt

end Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Rank
