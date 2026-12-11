module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Defs

/-! # Sharp bounds, divergence and saturation -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Proofs

theorem advance_prefix (i : Nat) : advance (Set.Iio i) = Set.Iio (i+1) := by
  ext x; change (x = 0 ∨ ∃ z, z < i ∧ z+1 = x) ↔ x < i+1
  cases x <;> simp

theorem stages (i : Nat) : bounded advance i ∅ = Set.Iio i := by
  induction i with
  | zero => ext; simp [zero]
  | succ i ih =>
    rw [succ, ih, step, advance_prefix, Set.union_eq_left]
    exact Set.Iio_subset_Iio (Nat.le_succ _)

theorem growing : unbounded advance ∅ = Part.none ∧ least advance ∅ = Set.univ := by
  constructor
  · apply (diverges _ _).mpr
    intro i; rw [stages, stages, Set.ssubset_def]
    exact ⟨Set.Iio_subset_Iio (Nat.le_succ _), fun h => (Nat.lt_irrefl _) (h (Nat.lt_succ_self i))⟩
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    apply bounded_le ∅ (x+1) advance
    rw [stages]; exact Nat.lt_succ_self _

theorem capped_stages (k i : Nat) (hi : i ≤ k) : bounded (capped k) i ∅ = Set.Iio i := by
  induction i with
  | zero => ext; simp [zero]
  | succ i ih =>
    rw [succ, ih (Nat.le_of_succ_le hi)]
    change Set.Iio k ∩ advance (Set.Iio i) ∪ Set.Iio i = _
    rw [advance_prefix, Set.inter_eq_right.mpr (Set.Iio_subset_Iio hi)]
    exact Set.union_eq_left.mpr (Set.Iio_subset_Iio (Nat.le_succ _))

/-- Exactly k steps and k newly added elements, for every k. -/
theorem sharp (k : Nat) :
    (least (capped k) ∅).ncard = k ∧
    ∀ i, bounded (capped k) i ∅ = least (capped k) ∅ ↔ k ≤ i := by
  have stableK := (exact_iff ∅ k (capped k)).mpr (by
    rw [capped_stages _ _ le_rfl]; exact Set.inter_subset_left)
  have reach : least (capped k) ∅ = Set.Iio k := stableK.symm.trans (capped_stages k k le_rfl)
  constructor
  · rw [reach, show Set.Iio k = ↑(Finset.range k) by ext; simp]
    simp only [Set.ncard_coe_finset, Finset.card_range]
  · intro i
    constructor
    · intro e
      by_contra! h
      rw [capped_stages k i h.le, reach] at e
      have hi : i ∈ Set.Iio i := e.symm ▸ (show i ∈ Set.Iio k from h)
      exact (Nat.lt_irrefl i) hi
    · exact fun h => le_antisymm (bounded_le ∅ _ _) (stableK ▸ increasing (capped k) ∅ h)

theorem negation :
    let t : Set Int := {-3,-2,-1,1,2,3}
    bounded reflect 1 {1,2,3} = t ∧ bounded reflect 2 {1,2,3} = t ∧
    t ∈ unbounded reflect {1,2,3} := by
  let u : Set Int := {-3,-2,-1,1,2,3}
  have one : bounded reflect 1 {1,2,3} = u := by
    ext; simp [bounded, step, reflect, u, Set.image_insert_eq]; tauto
  have h : reflect u ⊆ u := by simp [reflect, u, Set.image_insert_eq, Set.insert_subset_iff]
  exact ⟨one, (succ _ _ 1).trans (one ▸ (step_eq _ _).mpr h), (returns _ _ _).mpr ⟨⟨1, one⟩, h⟩⟩

theorem mod_five :
    let t : Set Nat := {1,2,3,4}
    (∀ j, bounded twice (3+j) {1} = t) ∧ t ∈ unbounded twice {1} := by
  let u : Set Nat := {1,2,3,4}
  have three : bounded twice 3 {1} = u := by
    ext; simp [bounded, Function.iterate_succ_apply', step, twice, u]; tauto
  have h : twice u ⊆ u := by simp [twice, u, Set.image_insert_eq, Set.insert_subset_iff]
  refine ⟨fun j => ?_, (returns _ _ _).mpr ⟨⟨3, three⟩, h⟩⟩
  rw [Nat.add_comm, bounded, Function.iterate_add_apply, ← bounded, ← bounded, three, closed _ _ _ h]

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Proofs
