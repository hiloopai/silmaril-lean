module

import Silmaril.Formats.Dasl.Object.Format.Thms

/-! Checked examples for parser formats on DASL objects: injections and AST maps as
morphisms, composition, and preservation through the canonical functor to PERs. -/

namespace Silmaril.Formats.Dasl.NamedObject.FormatExamples

open CategoryTheory Silmaril.Formats.Parser

/-- `Fin 2 ↪ Fin 3`, keeping each name. -/
def widen : Fin 2 ↪ Fin 3 := Fin.castSuccEmb

/-- `Fin 3 ↪ Fin 4`, shifting each name up by one. -/
def shift : Fin 3 ↪ Fin 4 := Fin.succEmb 3

/-- Whether an object is an `obj` edge (`true`) or a `blob` edge (`false`). -/
def isObj {Name : Type} : NamedObject Name → Bool
  | .obj _ _ => true
  | .blob _ _ => false

/-- The format that reads only the kind of an object. -/
abbrev kindFormat (Name : Type) : ParserFormat := ⟨Name, Bool, ParseAST.graph isObj⟩

/-- Every injection is a morphism of kind formats, with the identity on ASTs. -/
def kindHom {Name Next : Type} (names : Name ↪ Next) : kindFormat Name ⟶ kindFormat Next :=
  ⟨names, id, fun s _ h => by cases s <;> exact h⟩

/-- Reading the full object, then its kind, is an AST map at a fixed name. -/
def identToKind (Name : Type) : identParser Name ⟶ kindFormat Name :=
  ⟨.refl Name, isObj, fun s _ h => by cases h; cases s <;> rfl⟩

/-- Composition of identity-parser morphisms is composition of injections. -/
example : identParserHom widen ≫ identParserHom shift = identParserHom (widen.trans shift) := by simp

example : (identParserHom widen ≫ identParserHom shift).names 1 = 2 := rfl

/-- A composite mixing an injection and an AST map. -/
example : (identParserHom widen ≫ identToKind (Fin 3)).ast (.obj 0 .null) = true := rfl

/-- The kind PER relates two objects of the same kind, whatever their names and content. -/
example : (ParserFormat.perFunctor.obj (kindFormat (Fin 2))).per.rel (.obj (0 : Fin 2) .null) (.obj (1 : Fin 2) (.bool true)) :=
  (ParseAST.per_graph _ _ _).mpr rfl

/-- Preservation through the canonical functor along a composite morphism. -/
example : (ParserFormat.perFunctor.obj (kindFormat (Fin 4))).per.rel
    ((NamedObject.obj (0 : Fin 2) .null).rename (widen.trans shift))
    ((NamedObject.obj (1 : Fin 2) (.bool true)).rename (widen.trans shift)) :=
  (ParserFormat.perFunctor.map (kindHom widen ≫ kindHom shift)).map_rel
    ((ParseAST.per_graph _ _ _).mpr rfl)

/-- The identity parser generates `exact`; the pulled-back identity parser `erased`. -/
example : ParserFormat.perFunctor.obj (identParser (Fin 2)) = exactFormat (Fin 2) := perFunctor_identParser _

example : (ParserFormat.perFunctor.obj (ofValueParserFormat (Fin 2) ⟨ValueObject, ParseAST.ident⟩)).per.rel
    (.obj (0 : Fin 2) .null) (.obj (1 : Fin 2) .null) :=
  (per_ofValueParser (Name := Fin 2) ⟨ValueObject, ParseAST.ident⟩ (left := .obj 0 .null)
    (right := .obj 1 .null)).mpr ((ParseAST.per_ident _ _).mpr rfl)

/-- In the existing PER category (#9613). -/
example : (ParserFormat.perFunctor ⋙ Format.toPerObj ⋙ PerObj.toPerCat).obj (kindFormat (Fin 2)) =
    Formats.relationsToPER.obj (ParseAST.Obj.toEncCat₂.obj (ParserFormat.toParseObj.obj (kindFormat (Fin 2)))) := by
  rw [ParserFormat.perFunctor_comp_toPerCat]; rfl

end Silmaril.Formats.Dasl.NamedObject.FormatExamples
