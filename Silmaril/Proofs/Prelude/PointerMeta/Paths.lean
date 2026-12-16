module

public import Silmaril.Prelude.PointerMeta.ShapeThms
import Init.Data.List.Nat.Pairwise

public section
namespace Silmaril.Proofs.Prelude.PointerMeta

open Silmaril.PointerMeta CReflect

variable (T : Type) [HasShape T] [c : Children T] [o : Overrides T] (p : Info → Bool)

theorem mem_paths (x : Path T) :
    x ∈ paths T p ↔ c.policy.storesPayload ∧ p (o.info x.1 x.2) := by
  unfold paths
  split
  next h =>
    simp only [h, true_and, List.mem_flatMap, List.mem_finRange, List.mem_map, mem_select]
    constructor
    · rintro ⟨_, i, hi, rfl⟩
      exact hi
    · rintro hx
      refine ⟨(shapeOf T).variants.toFin x.1, ?_⟩
      rw [Slots.from_to]
      exact ⟨x.2, hx, rfl⟩
  next h => simp [h]

theorem ordered : (paths T p).Pairwise (Path.Before T) := by
  unfold paths
  split
  next =>
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      let v := (shapeOf T).variants.fromFin j
      exact (positions_ordered ((shapeOf T).fields v) (fields T v) p).imp
        fun h => .inr ⟨rfl, h⟩
    · apply (List.pairwise_lt_finRange _).imp
      intro a b hab x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      left
      simpa only [Path.ordinal, Slots.to_from] using (show a.val < b.val from hab)
  next => exact .nil

end Silmaril.Proofs.Prelude.PointerMeta
