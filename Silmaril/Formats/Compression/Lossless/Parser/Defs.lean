module

public import Silmaril.Formats.Compression.Lossless.Bundled.Defs
public import Silmaril.Formats.Compression.Lossless.Carrier.Defs
public import Mathlib.CategoryTheory.Equivalence

/-! # Lawful codes and unambiguous whole-input parsers

Two categories with the same shape and different meanings:

- `LawfulCoded`: a plaintext type with a lawful code `Lossless α`. A morphism
  is a plaintext map that keeps every encoding valid on the same stored bytes.
  This is the full subcategory of `Coded` on lawful objects.
- `WholeParser`: an output type with a relation saying which **whole inputs**
  parse to which outputs, with at most one output per input. A morphism is an
  output map that keeps every successful parse on the same input bytes.

`toParser` and `ofParser` translate between them, and both composites are
identity functors on the nose, so the categories are isomorphic.

Only this class of parsers is covered: relational, whole-input (no
unconsumed suffix), unambiguous, and without effects. Prefix parsers,
executable parsers with their failure and resource behaviour, effectful
parsers and ambiguous grammars are not claimed to fit. The isomorphism also
does not make `Lossless α` a parser type: the two keep separate names because
they are read differently (stored-to-plaintext denotation versus
input-to-output recognition). -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

universe u

/-- A plaintext type with a lawful code. -/
structure LawfulCoded where
  Carrier : Type u
  code : Lossless Carrier

/-- A plaintext map that keeps encodings valid on the same stored bytes. -/
structure LawfulCoded.Hom (X Y : LawfulCoded.{u}) where
  map : X.Carrier → Y.Carrier
  preserves : Rel.Preserves map X.code.rel Y.code.rel

@[ext] theorem LawfulCoded.Hom.ext {X Y : LawfulCoded.{u}} {f g : LawfulCoded.Hom X Y} (h : f.map = g.map) :
    f = g := by
  cases f; cases g; cases h; rfl

instance : Category LawfulCoded.{u} where
  Hom := LawfulCoded.Hom
  id X := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.map ∘ f.map, fun s x h => g.preserves _ _ (f.preserves s x h)⟩

/-- An unambiguous relational whole-input byte parser. -/
structure WholeParser where
  Out : Type u
  parses : Bytes → Out → Prop
  unambiguous : ∀ {x y : Out} {input : Bytes}, parses input x → parses input y → x = y

/-- An output map that keeps successful parses on the same input. -/
structure WholeParser.Hom (P Q : WholeParser.{u}) where
  map : P.Out → Q.Out
  preserves : ∀ input x, P.parses input x → Q.parses input (map x)

@[ext] theorem WholeParser.Hom.ext {P Q : WholeParser.{u}} {f g : WholeParser.Hom P Q} (h : f.map = g.map) :
    f = g := by
  cases f; cases g; cases h; rfl

instance : Category WholeParser.{u} where
  Hom := WholeParser.Hom
  id P := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.map ∘ f.map, fun s x h => g.preserves _ _ (f.preserves s x h)⟩

/-- Read a lawful code as a parser: stored bytes are inputs, plaintexts outputs. -/
def toParser : LawfulCoded.{u} ⥤ WholeParser.{u} where
  obj X := ⟨X.Carrier, X.code.rel, X.code.lawful⟩
  map f := ⟨(f : LawfulCoded.Hom _ _).map, (f : LawfulCoded.Hom _ _).preserves⟩

/-- Read an unambiguous parser as a lawful code. -/
def ofParser : WholeParser.{u} ⥤ LawfulCoded.{u} where
  obj P := ⟨P.Out, ⟨P.parses, P.unambiguous⟩⟩
  map f := ⟨(f : WholeParser.Hom _ _).map, (f : WholeParser.Hom _ _).preserves⟩

/-- Forget lawfulness: the inclusion into all coded objects. -/
def LawfulCoded.toCoded : LawfulCoded.{u} ⥤ Coded.{u} where
  obj X := ⟨X.Carrier, X.code.rel⟩
  map f := ⟨(f : LawfulCoded.Hom _ _).map, (f : LawfulCoded.Hom _ _).preserves⟩

end Silmaril.Formats.Compression.Lossless
