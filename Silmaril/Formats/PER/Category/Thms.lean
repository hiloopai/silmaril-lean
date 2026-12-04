module

public import Silmaril.Formats.PER.Category.Defs
public import Silmaril.Semantics.CategoryTheory.Nonempty

public import Silmaril.Proofs.Formats.PER.Category.Basic

@[expose] public section

open CategoryTheory

namespace Silmaril.Formats.PER.Category

def nonemptyToPER : Silmaril.Semantics.CategoryTheory.NonemptyType ⥤ Obj :=
  Silmaril.Proofs.Formats.PER.Category.nonemptyToPER

def pointedToPER : Pointed.{0} ⥤ Obj :=
  Silmaril.Proofs.Formats.PER.Category.pointedToPER

noncomputable def partialFunToPER : PartialFun.{0} ⥤ Obj :=
  Silmaril.Proofs.Formats.PER.Category.partialFunToPER

def StrictPERMap {X Y : Pointed.{0}} (f : pointedToPER.obj X ⟶ pointedToPER.obj Y) : Prop :=
  (f.fn ⟨X.point, by change X.point = X.point; rfl⟩).val = Y.point

theorem pointedToPER_map_range_iff {X Y : Pointed.{0}} (f : pointedToPER.obj X ⟶ pointedToPER.obj Y) :
    (∃ g : X ⟶ Y, pointedToPER.map g = f) ↔ StrictPERMap f :=
  Silmaril.Proofs.Formats.PER.Category.pointedToPER_map_range_iff f

theorem pointedToPER_not_full : ¬ pointedToPER.Full :=
  Silmaril.Proofs.Formats.PER.Category.pointedToPER_not_full

def falsePointed : Pointed.{0} := Pointed.of (false : Bool)
def trueConstant : pointedToPER.obj falsePointed ⟶ pointedToPER.obj falsePointed :=
  { fn := fun _ => ⟨true, rfl⟩, respects := by intro x y h; rfl }

example : ¬ StrictPERMap trueConstant := by
  exact Silmaril.Proofs.Formats.PER.Category.trueConstant_not_strict

end Silmaril.Formats.PER.Category
