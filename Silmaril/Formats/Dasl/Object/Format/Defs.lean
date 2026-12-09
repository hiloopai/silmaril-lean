module

public import Silmaril.Formats.Dasl.Object.Defs
public import Silmaril.Formats.Parser.Category.Defs

/-!
# Parser formats on DASL objects, and their canonical functor to PERs

`Silmaril.Formats.Dasl.Object` has categories whose objects already are PERs
(`NamedObject.FixedFormat`, `NamedObject.Format`). This module adds the categories
of **formats**: parsers (`Silmaril.Formats.Parser.ParseAST`) whose carrier is a
DASL object carrier, with morphisms that are maps on ASTs and, when names vary,
injections on names acting on the carrier. The canonical functor from formats to
PERs is the generated parser PER (`ParseAST.perOf`, #9607).

## Fixed carrier

The existing `ParseAST.CarrierObj S` (sound AST maps at a fixed carrier) is used
as is:

* `ValueObject.ParserFormat := ParseAST.CarrierObj ValueObject`;
* `NamedObject.FixedParserFormat Name := ParseAST.CarrierObj (NamedObject Name)`.

Their canonical functors to PERs are the existing `ParseAST.CarrierObj.perFunctor`.

## Varying names

`NamedObject.ParserFormat` has objects `(Name, A, rel : ParseAST (NamedObject Name) A)`.
A morphism is an injection `names : Name ↪ Next` together with an AST map
`ast : A → B`, such that every parse `rel s a` is carried to a parse
`rel' (s.rename names) (ast a)`: a functional parser square whose carrier map is
the renaming.

* `ParserFormat.toParseObj : ParserFormat ⥤ ParseAST.Obj` (carrier map `rename`).
* `ParserFormat.perFunctor : ParserFormat ⥤ NamedObject.Format`, the canonical
  functor to PERs: `(Name, A, rel) ↦ (Name, perOf rel)`, and a morphism goes to its
  injection on names. Its transport law is `ParseAST.Hom.per_map`.
* `ParserFormat.fixed Name : FixedParserFormat Name ⥤ ParserFormat` includes the
  fixed-name category with the identity injection.
* `ParserFormat.names` and `ParserFormat.astFunctor` forget to the name and AST types.

## Unnamed to named

`NamedObject.ofValueParser Name : ValueObject.ParserFormat ⥤ FixedParserFormat Name`
precomposes with `erase` (`ParseAST.precomp`). Every injection on names is a
morphism between these (`ofValueParserHom`), and the square from a pulled-back
format to the unnamed one is the existing `ParseAST.cartesian erase`.

The compatibility laws, including the commuting squares with
`ParseAST.perFunctor`, `ParseAST.CarrierObj.perFunctor` and the existing
`Formats.PerCat` bridge of #9613, are in `Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser

/-- Formats on unnamed objects: parsers from the fixed carrier `ValueObject`. -/
abbrev ValueObject.ParserFormat := ParseAST.CarrierObj.{0, 0} ValueObject

namespace NamedObject

/-- Formats on named objects with a fixed name type. -/
abbrev FixedParserFormat (Name : Type) := ParseAST.CarrierObj.{0, 0} (NamedObject Name)

/-- A format on named objects whose name type may vary. -/
structure ParserFormat : Type 1 where
  /-- The name type. -/
  Name : Type
  /-- The AST type. -/
  A : Type
  /-- The parser. -/
  rel : ParseAST (NamedObject Name) A

/-- An injection on names and an AST map carrying parses to parses. -/
@[ext] structure ParserFormat.Hom (X Y : ParserFormat) : Type where
  /-- The injection on names; the carrier map is its renaming. -/
  names : X.Name ↪ Y.Name
  /-- The AST map. -/
  ast : X.A → Y.A
  sound : ∀ ⦃s a⦄, X.rel s a → Y.rel (s.rename names) (ast a)

instance ParserFormat.instCategory : Category.{0} ParserFormat where
  Hom := ParserFormat.Hom
  id X := ⟨.refl X.Name, id, fun s a h => by rwa [rename_refl]⟩
  comp f g := ⟨f.names.trans g.names, g.ast ∘ f.ast, fun s a h => by
    rw [rename_trans]; exact g.sound (f.sound h)⟩

namespace ParserFormat

/-- A format with varying names as a parser square category object; the carrier map
of a morphism is its renaming. -/
def toParseObj : ParserFormat ⥤ ParseAST.Obj.{0, 0} where
  obj X := ⟨NamedObject X.Name, X.A, X.rel⟩
  map f := ⟨rename f.names, f.ast, f.sound⟩
  map_id _ := ParseAST.Hom.ext (funext rename_id) rfl
  map_comp _ _ := ParseAST.Hom.ext (funext fun _ => rename_trans _ _ _) rfl

/-- The canonical functor to PER formats: the generated parser PER. -/
def perFunctor : ParserFormat ⥤ Format where
  obj X := ⟨X.Name, ParseAST.perOf X.rel⟩
  map f := ⟨f.names, fun _ _ h => ParseAST.Hom.per_map (toParseObj.map f) h⟩

/-- A fixed name type: an AST map goes to the identity injection. -/
def fixed (Name : Type) : FixedParserFormat Name ⥤ ParserFormat where
  obj X := ⟨Name, X.A, X.rel⟩
  map f := ⟨.refl Name, f.ast, fun s a h => by rw [rename_refl]; exact f.sound h⟩

/-- Forget to the name type. -/
def names : ParserFormat ⥤ Type where
  obj X := X.Name
  map f := TypeCat.ofHom f.names

/-- Forget to the AST type. -/
def astFunctor : ParserFormat ⥤ Type where
  obj X := X.A
  map f := TypeCat.ofHom f.ast

end ParserFormat

/-- Pull an unnamed format back along `erase`, for the name type `Name`. -/
def ofValueParser (Name : Type) : ValueObject.ParserFormat ⥤ FixedParserFormat Name where
  obj X := ⟨X.A, ParseAST.precomp erase X.rel⟩
  map f := ⟨f.ast, fun _ _ h => f.sound h⟩

/-- An unnamed format pulled back to `Name`, as a format with varying names. -/
abbrev ofValueParserFormat (Name : Type) (X : ValueObject.ParserFormat) : ParserFormat :=
  (ParserFormat.fixed Name).obj ((ofValueParser Name).obj X)

/-- Every injection on names is a morphism of pulled-back formats, with the identity
on ASTs. -/
def ofValueParserHom (X : ValueObject.ParserFormat) {Name Next : Type} (names : Name ↪ Next) :
    ofValueParserFormat Name X ⟶ ofValueParserFormat Next X :=
  ⟨names, id, fun (s : NamedObject Name) a h => by
    show X.rel (s.rename names).erase a
    rw [erase_rename]; exact h⟩

/-- The parser that reads a named object as itself. -/
abbrev identParser (Name : Type) : ParserFormat := ⟨Name, NamedObject Name, ParseAST.ident⟩

/-- Every injection on names renames the identity parser. -/
def identParserHom {Name Next : Type} (names : Name ↪ Next) : identParser Name ⟶ identParser Next :=
  ⟨names, rename names, fun _ _ h => congrArg (rename names) h⟩

end NamedObject

end Silmaril.Formats.Dasl
