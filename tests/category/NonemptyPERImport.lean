import Silmaril.Formats.PER.Category.Thms

open CategoryTheory
open Silmaril.Formats.PER.Category

example : nonemptyToPER.Faithful := inferInstance
example : nonemptyToPER.Full := inferInstance
example : partialFunToPER.Faithful := inferInstance

example : ∃ g : (Pointed.of (PUnit.unit : PUnit) ⟶ Pointed.of (PUnit.unit : PUnit)),
    pointedToPER.map g = pointedToPER.map g := ⟨𝟙 _, rfl⟩

example : ¬ pointedToPER.Full := pointedToPER_not_full

example :
    ∃ (f : pointedToPER.obj (Pointed.of (none : Option PUnit)) ⟶
      pointedToPER.obj (Pointed.of (none : Option PUnit))),
      ¬ StrictPERMap f := by
  refine ⟨{ fn := fun _ => ⟨some PUnit.unit, rfl⟩, respects := by intro x y h; rfl }, ?_⟩
  intro h
  change some PUnit.unit = none at h
  cases h
