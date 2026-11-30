module

public import Silmaril.Cerberus.Link.Defs
import Silmaril.Semantics.Footprint.Thms

public section
namespace Silmaril.Cerberus.Link.Proofs

open Silmaril.Semantics

theorem resolves {left right : View} (w : Witness left right)
    {req : Obligation} (required : req ∈ (left.merge right).requirements) :
    ∃ offered ∈ (left.merge right).definitions,
      Footprint.Resolution policy .staticLink req.unit offered.unit
        (keys (left.merge right)) (keys (left.merge right)) req.key ⟨req, offered⟩ := by
  have reqEither := Footprint.Rows.mem_mergeRows.mp required
  have accepted := List.all_eq_true.mp w.strong.2.2 req (List.mem_append.mpr reqEither)
  obtain ⟨offered, exported, passed⟩ := List.any_eq_true.mp accepted
  simp only [Bool.and_eq_true, List.contains_eq_mem, bne_iff_ne, beq_iff_eq] at passed
  obtain ⟨⟨⟨defined, otherUnit⟩, keyEq⟩, typeEq⟩ := passed
  exact ⟨offered, Footprint.Rows.mem_mergeRows.mpr (List.mem_append.mp (of_decide_eq_true defined)),
    ⟨⟨req, required, rfl⟩, ⟨offered, Footprint.Rows.mem_mergeRows.mpr (List.mem_append.mp exported),
      keyEq⟩, Ne.symm otherUnit, rfl, rfl, rfl, keyEq, typeEq⟩⟩

end Silmaril.Cerberus.Link.Proofs
