module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
public import Silmaril.Cerberus.Bmc.Cat.Closure.Rank.Defs
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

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

theorem predecessorRank_strict {n : Nat} (m : Matrix n)
    (acyclic : ∀ a, ¬ Relation.TransGen m.Holds a a) {a b : Fin n} (edge : m.Holds a b) :
    m.predecessorRank a < m.predecessorRank b := by
  let preds (q : Fin n) := Finset.univ.filter fun p => m.plus p q = true
  simp only [Matrix.predecessorRank, Cached.close_eq, Vector.getElem_ofFn]
  change (preds a).card < (preds b).card
  have path (p q : Fin n) : p ∈ preds q ↔ Relation.TransGen m.Holds p q := by
    simpa only [preds, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.Holds] using m.plus_iff p q
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun p hp => (path p b).mpr (((path p a).mp hp).tail edge), ?_⟩
  intro eq
  exact acyclic a ((path a a).mp (eq ▸ (path a b).mpr (.single edge)))

end Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Rank
