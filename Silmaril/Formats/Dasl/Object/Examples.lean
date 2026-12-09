module

import Silmaril.Formats.Dasl.Object.Thms

/-! Checked examples for DASL object carriers: injections, composition, and the
preservation and reflection behaviour of the named PERs. Names are `Fin n`. -/

namespace Silmaril.Formats.Dasl.NamedObject.Examples

open CategoryTheory

/-- `Fin 2 ↪ Fin 3`, keeping each name. -/
def widen : Fin 2 ↪ Fin 3 := Fin.castSuccEmb

/-- `Fin 3 ↪ Fin 4`, shifting each name up by one. -/
def shift : Fin 3 ↪ Fin 4 := Fin.succEmb 3

/-- An object named `0` whose target is an object named `1` over `null`. -/
def nested : NamedObject (Fin 2) := .obj 0 (.obj 1 .null)

/-- The same shape with the nested name changed. -/
def renamedInside : NamedObject (Fin 2) := .obj 0 (.obj 0 .null)

/-- Injection renames the top-level and the nested name. -/
example : nested.rename widen = .obj 0 (.obj 1 .null) := rfl

/-- Composition of injections is renaming twice. -/
example : (nested.rename widen).rename shift = nested.rename (widen.trans shift) := rename_comp _ _ _

example : nested.rename (widen.trans shift) = .obj 1 (.obj 2 .null) := rfl

/-- Composition in the category of named formats is composition of injections. -/
example : exactHom widen ≫ exactHom shift = exactHom (widen.trans shift) := by simp

example : (exactHom widen ≫ exactHom shift).names 1 = 2 := rfl

/-- Preservation through a composite morphism of erased formats. -/
example : (erased (Fin 4)).rel (nested.rename (widen.trans shift)) (renamedInside.rename (widen.trans shift)) :=
  (erasedHom widen ≫ erasedHom shift).map_rel (s := nested) (t := renamedInside) rfl

/-! ### Name sensitivity versus erasure -/

/-- `exact` observes nested names. -/
example : ¬ (exact (Fin 2)).rel nested renamedInside := by
  simp [nested, renamedInside]

/-- `linked` observes only the top-level link, so it relates them. -/
example : (linked (Fin 2)).rel nested renamedInside := rfl

/-- `erased` relates objects that differ only in names. -/
example : (erased (Fin 2)).rel (.obj 0 .null) (.obj 1 .null) := rfl

/-- `linked` does not. -/
example : ¬ (linked (Fin 2)).rel (.obj 0 .null) (.obj 1 .null) := by
  simp [link]

/-- `erased` still observes kind and bytes. -/
example : ¬ (erased (Fin 2)).rel (.obj 0 (.bytes .empty)) (.blob 0 .empty) := not_erased_obj_blob

example : (exact (Fin 2)) < erased (Fin 2) := exact_lt_erased (by decide : (0 : Fin 2) ≠ 1)

/-! ### A non-injective renaming -/

/-- Collapsing all names to `Unit` merges two different blobs. -/
example : (blob (0 : Fin 2) .empty) ≠ blob 1 .empty ∧
    (blob (0 : Fin 2) .empty).rename (fun _ => ()) = (blob 1 .empty).rename (fun _ => ()) :=
  rename_collapse (left := (0 : Fin 2)) (right := 1) (by decide) rfl _

/-- So the collapse does not reflect `exact`, unlike every injection. -/
example : ¬ ∀ left right : NamedObject (Fin 2),
    (exact Unit).rel (left.rename fun _ => ()) (right.rename fun _ => ()) → (exact (Fin 2)).rel left right :=
  fun h => absurd (exact_reflect_iff.mp h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Erasure is transported by the collapse in both directions. -/
example : (erased Unit).rel ((blob (0 : Fin 2) .empty).rename fun _ => ()) ((blob 1 .empty).rename fun _ => ()) ↔
    (erased (Fin 2)).rel (blob 0 .empty) (blob 1 .empty) :=
  erased_rename_iff (left := blob (0 : Fin 2) .empty) (right := blob 1 .empty) (fun _ => ())

/-! ### Views of the general DASL carrier -/

example : ofNamed? (Tree.obj (0 : Fin 2) .null : Named (Fin 2)) = some (.obj 0 .null) := rfl

example : ofNamed? (Tree.null : Named (Fin 2)) = none := rfl

example : (nested.erase).toValue = Value.obj (Value.obj .null) := rfl

example : ValueObject.unitEquiv (.blob .empty) = .blob () .empty := rfl

end Silmaril.Formats.Dasl.NamedObject.Examples
