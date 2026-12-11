module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Reach

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Library.Collections.Sets.Iteration
variable {α : Type} (R : Set (α × α)) (x : α)

theorem least_eq : least (predecessors R) {x} = {y | reaches R y x} := by
  obtain ⟨⟨seed, closed⟩, small⟩ := least_isLeast {x} (predecessors R)
  apply Set.Subset.antisymm
  · refine small ⟨Set.singleton_subset_iff.mpr .refl, ?_⟩
    rintro y ⟨z, hz, edge⟩
    exact Relation.ReflTransGen.head edge hz
  · intro y hy
    change Relation.ReflTransGen _ y x at hy
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl => exact seed (Set.mem_singleton _)
    | head edge _ ih => exact closed ⟨_, ih, edge⟩

theorem budget (fin : (endpoints R).Finite) :
    bounded (predecessors R) (endpoints R).ncard {x} = least (predecessors R) {x} := by
  have limit := (least_isLeast {x} (predecessors R)).2
    (show {x} ⊆ endpoints R ∪ {x} ∧ predecessors R (endpoints R ∪ {x}) ⊆ endpoints R ∪ {x} from
      ⟨Set.subset_union_right, fun y ⟨z, _, h⟩ => Or.inl (Or.inl ⟨(y,z), h, rfl⟩)⟩)
  apply ((returns_least {x} (predecessors R) _).mp ?_).2
  refine finite_growth _ _ _ fin fun i y ⟨hy, ne⟩ => ?_
  exact (limit (bounded_le {x} i (predecessors R) hy)).resolve_right ne

theorem chain_miss (n : Nat) : reaches chain (n+1) 0 ∧ n+1 ∉ bounded (predecessors chain) n {0} := by
  have hit (k : Nat) : reaches chain k 0 := by
    induction k with
    | zero => exact .refl
    | succ k ih => exact Relation.ReflTransGen.head (show (k+1,k) ∈ chain from rfl) ih
  have limit (k : Nat) : bounded (predecessors chain) k {0} ⊆ Set.Iic k := by
    induction k with
    | zero => rw [zero]; exact Set.singleton_subset_iff.mpr (Nat.le_refl 0)
    | succ k ih =>
      rw [succ]
      rintro y (⟨z, hz, edge⟩ | old)
      · change y = z+1 at edge
        exact edge.symm ▸ Nat.succ_le_succ (ih hz)
      · exact Nat.le_succ_of_le (ih old)
  exact ⟨hit _, fun h => Nat.not_succ_le_self n (limit n h)⟩

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
