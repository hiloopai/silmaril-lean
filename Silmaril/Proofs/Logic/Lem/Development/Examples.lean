module

public import Silmaril.Logic.Lem.Development.Examples.Defs

public section

namespace Silmaril.Logic.Lem.Development.Examples.Open.Proofs

open Core

theorem imported_models :
    imported.admitted = Set.range (fun b => join (runtime base) (table b)) := by
  erw [imported, Contract.admitted_extend, fixed, no_laws]
  ext N
  constructor
  · rintro ⟨he, ⟨b, hv⟩, _⟩
    refine ⟨b, ?_⟩
    have hh : N.reduct Hom.left = runtime base := he
    change (N.reduct Hom.right).terms = @table N.types b at hv
    exact ((congrArg (fun M => join M (@table M.types b)) hh.symm).trans
      (congrArg (join (N.reduct Hom.left)) hv.symm)).trans (join_reduct N)
  · rintro ⟨b, rfl⟩
    exact ⟨rfl, (admitted_primitives allowed _ _).mpr ⟨b, rfl⟩⟩

theorem models : env.contract.admitted = Set.range model := by
  change (imported.define (Elaboration.define body)).admitted = _
  erw [define_image, imported_models, ← Set.range_comp]
  rfl

end Silmaril.Logic.Lem.Development.Examples.Open.Proofs
