module

public import Silmaril.Formats.PER.Category.Defs
public import Silmaril.Semantics.CategoryTheory.Nonempty

import Silmaril.Proofs.Formats.PER.Category.Basic

@[expose] public section

open CategoryTheory

namespace Silmaril.Formats.PER.Category

def StrictPERMap {X Y : Pointed.{0}} (f : pointedToPER.obj X ⟶ pointedToPER.obj Y) : Prop :=
  (f.fn ⟨X.point, by change X.point = X.point; rfl⟩).val = Y.point

theorem pointedToPER_map_range_iff {X Y : Pointed.{0}} (f : pointedToPER.obj X ⟶ pointedToPER.obj Y) :
    (∃ g : X ⟶ Y, pointedToPER.map g = f) ↔ StrictPERMap f :=
  Silmaril.Proofs.Formats.PER.Category.pointedToPER_map_range_iff f

theorem pointedToPER_not_full : ¬ pointedToPER.Full :=
  Silmaril.Proofs.Formats.PER.Category.pointedToPER_not_full

theorem partialFunToPER_map_range_iff {X Y : PartialFun.{0}}
    (f : partialFunToPER.obj X ⟶ partialFunToPER.obj Y) :
    (∃ g : X ⟶ Y, partialFunToPER.map g = f) ↔
      (f.fn ⟨none, by change none = none; rfl⟩).val = none :=
  Silmaril.Proofs.Formats.PER.Category.partialFunToPER_map_range_iff f

theorem partialFunToPER_not_full : ¬ partialFunToPER.Full :=
  Silmaril.Proofs.Formats.PER.Category.partialFunToPER_not_full


instance : nonemptyToPER.Faithful := Silmaril.Proofs.Formats.PER.Category.nonemptyToPER_faithful
instance : nonemptyToPER.Full := Silmaril.Proofs.Formats.PER.Category.nonemptyToPER_full
instance : pointedToPER.Faithful := Silmaril.Proofs.Formats.PER.Category.pointedToPER_faithful
instance : partialFunToPER.Faithful := Silmaril.Proofs.Formats.PER.Category.partialFunToPER_faithful
def falsePointed : Pointed.{0} := Pointed.of (false : Bool)
def trueConstant : pointedToPER.obj falsePointed ⟶ pointedToPER.obj falsePointed :=
  { fn := fun _ => ⟨true, rfl⟩, respects := by intro x y h; rfl }

example : ¬ StrictPERMap trueConstant := by
  intro h
  exact Bool.noConfusion h

end Silmaril.Formats.PER.Category
