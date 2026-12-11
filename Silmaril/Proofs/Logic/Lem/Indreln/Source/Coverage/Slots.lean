module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Proofs
open Reconstruction
variable {rs : List Surface.Rule}

theorem operands (rs : List Surface.Rule) (ts ms) :
    (slots rs).map Slot.expr = Whole.operands (.relations ts ms rs) := by
  have row (k : Fin rs.length) :
      (Slot.row k).map Slot.expr = (rs.get k).premise :: (rs.get k).args := by
    simp [Slot.row, Slot.expr, List.map_ofFn, Function.comp_def]
  simp only [slots, List.map_flatMap, row, Whole.operands]
  conv_rhs => rw [← List.ofFn_get rs, List.ofFn_eq_map, List.flatMap_map]

private theorem row_mem {x : Slot rs} {k : Fin rs.length} : x ∈ Slot.row k ↔ x.1 = k := by
  simp only [Slot.row, List.mem_cons, List.mem_ofFn]
  constructor
  · rintro (rfl | ⟨j, rfl⟩) <;> rfl
  · rintro rfl
    rcases x with ⟨i, _ | j⟩
    · left; rfl
    · exact .inr ⟨j, rfl⟩

theorem positions (rs : List Surface.Rule) : Function.Bijective (slots rs).get := by
  have unique : (slots rs).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun k _ => ?_, (List.nodup_finRange _).imp ?_⟩
    · rw [Slot.row, List.nodup_cons, List.nodup_ofFn]
      refine ⟨?_, fun _ _ h => Option.some.inj (eq_of_heq (Sigma.mk.inj h).2)⟩
      simp [List.mem_ofFn]
    · intro k l ne x h g
      exact ne ((row_mem.mp h).symm.trans (row_mem.mp g))
  refine ⟨fun _ _ h => unique.get_inj_iff.mp h, fun x => List.get_of_mem ?_⟩
  exact List.mem_flatMap.mpr ⟨x.1, List.mem_finRange _, row_mem.mpr rfl⟩

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Proofs
