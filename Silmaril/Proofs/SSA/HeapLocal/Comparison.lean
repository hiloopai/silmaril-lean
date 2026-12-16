module

public import Silmaril.SSA.HeapLocal.Comparison.Defs

public section

namespace Silmaril.SSA.HeapLocal.Predicate.Proofs

open _root_.SSA CategoryTheory
variable {W : Type} [SepAlg W] (X Y : Object W)

private theorem opposite_iff (c : Prog W X) (y : Y) (h k : W) (x : X) (z : Y) :
    (k, (x, z)) ∈ opposite X Y (c, y) h ↔ z = y ∧ (k, x) ∈ c h := by
  change (k, (x, z)) ∈ reindex Prod.swap (keep y c) h ↔ _
  simp [reindex, bind, keep, ret, and_comm]

theorem leftOrder_eq (c : Prog W X) (d : Prog W Y) :
    leftOrder X Y (c, d) = forward c d := by
  change bind (opposite X (T₁ Y) (c, d)) _ = _
  ext w ⟨k, x, y⟩
  rw [forward_iff]
  constructor
  · rintro ⟨v, ⟨a, t⟩, e, rfl, h⟩
    obtain ⟨rfl, he⟩ := (opposite_iff X (T₁ Y) c d _ _ _ _).mp e
    exact ⟨v, he, h⟩
  · rintro ⟨v, he, h⟩
    exact ⟨v, (x, d), (opposite_iff X (T₁ Y) c d _ _ _ _).mpr ⟨rfl, he⟩, rfl, h⟩

theorem rightOrder_eq (c : Prog W X) (d : Prog W Y) :
    rightOrder X Y (c, d) = backward c d := by
  change bind (keep c d) _ = _
  ext w ⟨k, x, y⟩
  rw [backward_iff]
  constructor
  · rintro ⟨v, ⟨t, a⟩, ⟨e, he⟩, h⟩
    change t = c at e
    subst t
    obtain ⟨rfl, hx⟩ := (opposite_iff X Y c a _ _ _ _).mp h
    exact ⟨v, he, hx⟩
  · rintro ⟨v, he, h⟩
    exact ⟨v, (c, y), ⟨rfl, he⟩, (opposite_iff X Y c y _ _ _ _).mpr ⟨rfl, h⟩⟩

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The tensor precondition holds even where the two strength composites differ. -/
theorem noncommutative (l : A) :
    Heap.empty ∈ (pairObj (T₁ (probeObj A)) (T₁ (allocObj A))).holds (probe l, allocate A) ∧
    leftOrder (probeObj A) (allocObj A) ≠ rightOrder (probeObj A) (allocObj A) := by
  refine ⟨⟨Heap.empty, Heap.empty, probe_wp l, allocate_wp, SepAlg.join_emp _⟩, fun e => ?_⟩
  have he := congrArg (fun f : Tracked _ _ => f.app (probe l, allocate A)) e
  rw [leftOrder_eq, rightOrder_eq] at he
  obtain ⟨yes, no⟩ := probe_order l
  exact no (he.symm ▸ yes)

end Silmaril.SSA.HeapLocal.Predicate.Proofs
