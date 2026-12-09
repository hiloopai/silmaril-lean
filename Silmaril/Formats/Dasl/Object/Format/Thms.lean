module

public import Silmaril.Formats.Dasl.Object.Format.Defs
public import Silmaril.Formats.Dasl.Object.Thms
public import Silmaril.Formats.Parser.Per.Category.Thms
import Silmaril.Proofs.Formats.Dasl.Object.Format

/-!
# Laws for parser formats on DASL objects

* The canonical functor `ParserFormat.perFunctor` commutes with the generic parser
  PER functor: `perFunctor ⋙ Format.toPerObj = toParseObj ⋙ ParseAST.perFunctor`,
  and at a fixed name type with `ParseAST.CarrierObj.perFunctor`
  (`fixed_comp_perFunctor`).
* Through the bridge of #9613 it lands in the existing `Formats.PerCat` as
  `relationsToPER` of the same relation (`perFunctor_comp_toPerCat`).
* Pulling an unnamed format back along `erase` commutes with taking PERs
  (`ofValueParser_comp_perFunctor`): the generated PER of the pulled-back parser is
  the pulled-back PER. This uses that `erase` is surjective whenever a name exists
  (the statement is vacuous otherwise).
* The identity parser generates `exact`, and the pulled-back identity parser
  generates `erased`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.NamedObject

open CategoryTheory Silmaril.Formats.Parser

namespace ParserFormat

@[simp] theorem id_names (X : ParserFormat) : (𝟙 X : X ⟶ X).names = .refl X.Name := rfl

@[simp] theorem comp_names {X Y Z : ParserFormat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).names = f.names.trans g.names := rfl

@[simp] theorem comp_ast {X Y Z : ParserFormat} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).ast = g.ast ∘ f.ast := rfl

@[simp] theorem toParseObj_map_carrier {X Y : ParserFormat} (f : X ⟶ Y) :
    (toParseObj.map f).carrier = rename f.names := rfl

@[simp] theorem perFunctor_obj (X : ParserFormat) : perFunctor.obj X = ⟨X.Name, ParseAST.perOf X.rel⟩ := rfl

@[simp] theorem perFunctor_map_names {X Y : ParserFormat} (f : X ⟶ Y) : (perFunctor.map f).names = f.names :=
  rfl

/-- The carrier map determines the injection, so forgetting to parser squares is faithful. -/
instance : toParseObj.Faithful where
  map_injective {_ _} {f g} h := Hom.ext
    (Function.Embedding.ext fun name => by
      exact (blob.inj (congrFun (congrArg ParseAST.Hom.carrier h) (blob name .empty))).1)
    (congrArg ParseAST.Hom.ast h)

/-- The canonical functor to PERs is the generic parser PER functor. -/
theorem perFunctor_comp_toPerObj : perFunctor ⋙ Format.toPerObj = toParseObj ⋙ ParseAST.perFunctor := rfl

/-- At a fixed name type the canonical functor is the fixed-carrier parser PER functor. -/
theorem fixed_comp_perFunctor (Name : Type) :
    fixed Name ⋙ perFunctor = ParseAST.CarrierObj.perFunctor _ ⋙ Format.fixed Name := rfl

/-- Into the existing PER category, via #9613: the PER of a DASL object format, passed
to quotients, is `relationsToPER` of its relation. -/
theorem perFunctor_comp_toPerCat :
    perFunctor ⋙ Format.toPerObj ⋙ PerObj.toPerCat =
      toParseObj ⋙ ParseAST.Obj.toEncCat₂ ⋙ Formats.relationsToPER := by
  rw [← Functor.assoc, perFunctor_comp_toPerObj, Functor.assoc, ParseAST.perFunctor_comp_toPerCat]

end ParserFormat

/-- The generated PER of a pulled-back format relates two named objects exactly when
the unnamed format relates their erasures. -/
theorem per_ofValueParser {Name : Type} (X : ValueObject.ParserFormat) {left right : NamedObject Name} :
    ParseAST.per ((ofValueParser Name).obj X).rel left right ↔ ParseAST.per X.rel left.erase right.erase :=
  Proofs.Formats.Dasl.Object.Format.per_ofValueParser X left right

/-- Taking PERs commutes with pulling back along `erase`. -/
theorem ofValueParser_comp_perFunctor (Name : Type) :
    ofValueParser Name ⋙ ParseAST.CarrierObj.perFunctor _ = ParseAST.CarrierObj.perFunctor _ ⋙ ofValue Name :=
  CategoryTheory.Functor.ext (fun X => CarrierPER.ext <| funext₂ fun _ _ => propext (per_ofValueParser X))
    (fun _ _ _ => Subsingleton.elim _ _)

/-- Renaming the pulled-back format along an injection has the identity AST map. -/
@[simp] theorem ofValueParserHom_ast (X : ValueObject.ParserFormat) {Name Next : Type} (names : Name ↪ Next) :
    (ofValueParserHom X names).ast = id := rfl

/-- Renaming then erasing is the erasure square: `erase` is natural in the injection. -/
theorem ofValueParserHom_comp_cartesian (X : ValueObject.ParserFormat) {Name Next : Type}
    (names : Name ↪ Next) :
    ParserFormat.toParseObj.map (ofValueParserHom X names) ≫ ParseAST.cartesian (erase (Name := Next)) X.rel =
      ParseAST.cartesian (erase (Name := Name)) X.rel :=
  ParseAST.Hom.ext (funext (erase_rename names)) rfl

/-- The identity parser generates name-sensitive equality. -/
theorem perFunctor_identParser (Name : Type) : ParserFormat.perFunctor.obj (identParser Name) = exactFormat Name :=
  congrArg (Format.mk Name) (CarrierPER.ext <| funext₂ fun s t => propext (ParseAST.per_ident s t))

@[simp] theorem identParserHom_comp {Name Next Last : Type} (first : Name ↪ Next) (second : Next ↪ Last) :
    identParserHom first ≫ identParserHom second = identParserHom (first.trans second) :=
  ParserFormat.Hom.ext rfl (funext (rename_comp first second))

/-- The pulled-back identity parser generates the name-erasing `erased`. -/
theorem perFunctor_ofValueParser_ident (Name : Type) :
    ParserFormat.perFunctor.obj (ofValueParserFormat Name ⟨ValueObject, ParseAST.ident⟩) = erasedFormat Name :=
  congrArg (Format.mk Name) (CarrierPER.ext <| funext₂ fun s t =>
    propext ((per_ofValueParser (X := ⟨ValueObject, ParseAST.ident⟩) (left := s) (right := t)).trans
      (ParseAST.per_ident _ _)))

end Silmaril.Formats.Dasl.NamedObject
