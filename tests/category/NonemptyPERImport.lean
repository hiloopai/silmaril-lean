import Silmaril.Formats.PER.Category.Thms

open CategoryTheory
open Silmaril.Formats.PER.Category

example : nonemptyToPER.Faithful := inferInstance
example : nonemptyToPER.Full := inferInstance
example : partialFunToPER.Faithful := inferInstance

example : ∃ g : (Pointed.of (PUnit.unit : PUnit) ⟶ Pointed.of (PUnit.unit : PUnit)),
    pointedToPER.map g = pointedToPER.map g := ⟨𝟙 _, rfl⟩

example : ¬ pointedToPER.Full := pointedToPER_not_full
example : ¬ partialFunToPER.Full := partialFunToPER_not_full

example {X Y : PartialFun.{0}} (f : partialFunToPER.obj X ⟶ partialFunToPER.obj Y) :
    (∃ g : X ⟶ Y, partialFunToPER.map g = f) ↔
      (f.fn ⟨none, by change none = none; rfl⟩).val = none :=
  partialFunToPER_map_range_iff f

example :
    ∃ (f : pointedToPER.obj (Pointed.of (none : Option PUnit)) ⟶
      pointedToPER.obj (Pointed.of (none : Option PUnit))),
      ¬ StrictPERMap f := by
  refine ⟨{ fn := fun _ => ⟨some PUnit.unit, rfl⟩, respects := by intro x y h; rfl }, ?_⟩
  intro h
  change some PUnit.unit = none at h
  cases h
