module

public import Silmaril.Formats.Dasl.Object.Defs
public import Silmaril.Formats.Parser.Category.Defs

/-!
# The object view of the general DASL carrier, as a parser

The object carriers of `Silmaril.Formats.Dasl.Object` are read off the general DASL
carrier by the partial views `NamedObject.ofNamed?` and `ValueObject.ofValue?`,
which are defined exactly on `obj` and `blob` roots. Here they are parsers in the
sense of `Silmaril.Formats.Parser` (`ParseAST`, functional), so the PERs of
`Silmaril.Formats.Parser.Per` apply to them:

* `NamedObject.view Name : ParseAST (Named Name) (NamedObject Name)`, and
  `NamedObject.erasedView Name`, the same view read after erasing every name.
* `ValueObject.view : ParseAST Value ValueObject`.
* Functional squares (`ParseAST.Obj` morphisms): `NamedObject.renameSquare names`
  for any map on names (carrier `Named.rename`, AST `NamedObject.rename`), and
  `NamedObject.eraseSquare Name` (carrier `Named.erase`, AST `NamedObject.erase`).

The laws are in `Thms`: the view PER on the general carrier is equality on
object-rooted trees, and pulled back along `toNamed` it is the name-sensitive
`NamedObject.exact`. The erased view's PER pulls back to the name-erasing
`NamedObject.erased`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser

/-- The object view of a DASL value. -/
def ValueObject.view : ParseAST Value ValueObject := ParseAST.ofPartial ValueObject.ofValue?

/-- `ValueObject.view` as an object of `ParseAST.Obj`. -/
abbrev ValueObject.viewObj : ParseAST.Obj.{0, 0} := ⟨Value, ValueObject, ValueObject.view⟩

namespace NamedObject

variable {Name Next : Type}

/-- The object view of a named DASL tree. -/
def view (Name : Type) : ParseAST (Named Name) (NamedObject Name) := ParseAST.ofPartial ofNamed?

/-- The object view of a named DASL tree after erasing all names. -/
def erasedView (Name : Type) : ParseAST (Named Name) ValueObject :=
  ParseAST.precomp Named.erase ValueObject.view

/-- `view Name` as an object of `ParseAST.Obj`. -/
abbrev viewObj (Name : Type) : ParseAST.Obj.{0, 0} := ⟨Named Name, NamedObject Name, view Name⟩

/-- Renaming is a functional square of views, for any map on names. -/
def renameSquare (names : Name → Next) : viewObj Name ⟶ viewObj Next :=
  ⟨Named.rename names, rename names, fun tree object h => by
    show ofNamed? (tree.rename names) = some (object.rename names)
    cases tree <;> cases h <;> rfl⟩

/-- Erasure is a functional square to the unnamed view. -/
def eraseSquare (Name : Type) : viewObj Name ⟶ ValueObject.viewObj :=
  ⟨Named.erase, erase, fun tree object h => by
    show ValueObject.ofValue? tree.erase = some object.erase
    cases tree <;> cases h <;> rfl⟩

end NamedObject

end Silmaril.Formats.Dasl
