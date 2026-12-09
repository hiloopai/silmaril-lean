module

public import Silmaril.Formats.Compression.Lossless.Parser.Defs
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The translations between lawful codes and unambiguous whole-input parsers
are mutually inverse on the nose, so the two categories are isomorphic (and in
particular equivalent). Lawful codes are the full subcategory of `Coded` on
lawful objects. -/

public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

universe u

/-- Code → parser → code is the identity functor. -/
theorem toParser_ofParser : toParser.{u} ⋙ ofParser = 𝟭 LawfulCoded.{u} := rfl

/-- Parser → code → parser is the identity functor. -/
theorem ofParser_toParser : ofParser.{u} ⋙ toParser = 𝟭 WholeParser.{u} := rfl

/-- The isomorphism, packaged as an equivalence with identity unit and counit. -/
def parserEquivalence : LawfulCoded.{u} ≌ WholeParser.{u} :=
  CategoryTheory.Equivalence.mk toParser ofParser (eqToIso toParser_ofParser.symm) (eqToIso ofParser_toParser)

/-- A parser's successful parses are exactly its code's encodings. -/
theorem toParser_parses (X : LawfulCoded.{u}) : (toParser.obj X).parses = X.code.rel := rfl

/-- Forgetting lawfulness is faithful. -/
instance : LawfulCoded.toCoded.{u}.Faithful :=
  ⟨fun {_ _} _ _ h => LawfulCoded.Hom.ext (congrArg (fun g : Coded.Hom _ _ => g.map) h)⟩

/-- Forgetting lawfulness is full. -/
instance : LawfulCoded.toCoded.{u}.Full :=
  ⟨fun {_ _} g => ⟨⟨(g : Coded.Hom _ _).map, (g : Coded.Hom _ _).preserves⟩, rfl⟩⟩

/-- Every image object is lawful, and every lawful object is an image. -/
theorem toCoded_lawful_iff (X : Coded.{u}) : X.Lawful ↔ ∃ Y, LawfulCoded.toCoded.obj Y = X :=
  ⟨fun h => ⟨⟨X.Carrier, ⟨X.rel, h⟩⟩, rfl⟩, by rintro ⟨Y, rfl⟩; exact Y.code.lawful⟩

end Silmaril.Formats.Compression.Lossless
