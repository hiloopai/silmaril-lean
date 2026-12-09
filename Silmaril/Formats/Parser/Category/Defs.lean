module

public import Silmaril.Formats.Parser.Lattice.Defs

@[expose] public section

/-!
# Parser categories with varying carrier and AST

## Functional squares: `ParseAST.Obj`

An object is a carrier `S`, an AST type `A` and a parser `rel : ParseAST S A`.
A morphism `X ⟶ Y` is a functional square: a carrier function
`carrier : X.S → Y.S` and an AST function `ast : X.A → Y.A` (both covariant)
with soundness `X.rel s a → Y.rel (carrier s) (ast a)`.  Composition is
componentwise composition of functions, so the laws hold definitionally.

Soundness of a square is a fixed-level inequality over the *source* carrier
against the target pulled back along the carrier function
(`ParseAST.square_iff_map_le`):
`map ast X.rel ≤ pull (graph carrier) Y.rel`.  This is the explicit connection
to the relational carrier reindexing `pull`, which is contravariant and is
functorial on `RelCarrier` (`FixedAST.carrierReindex`).  Relational carrier
arrows are not morphisms of `Obj`; they act on the fixed levels only.

`cartesian σ T : ⟨S, A, precomp σ T⟩ ⟶ ⟨S', A, T⟩` is the square with carrier
`σ` and identity AST map; its universal property is
`Silmaril.Formats.Parser.ParseAST.cartesian_lift`.

## Fixed carrier: `ParseAST.CarrierObj S`

For a fixed carrier `S`, objects are an AST type and a parser from `S`, and
morphisms are sound AST maps at the same carrier value.  For `S = Bytes` this
is the existing `ParserObj` (`CarrierObj.parserObjEquiv`).

* `CarrierObj.incl S : CarrierObj S ⥤ Obj` uses the identity carrier map.  It
  is faithful and injective on objects but not full: `Obj` has squares with a
  non-identity carrier function between such objects (`incl_not_full`).
* `IdCarrier S` is the identity-on-carrier subcategory of `Obj` on the objects
  with carrier `S`: its morphisms are the squares whose carrier function is
  `id`.  `CarrierObj S` is isomorphic to it (`CarrierObj.toIdCarrier` and
  `IdCarrier.toCarrierObj` are mutually inverse, `carrierObjIdCarrierEquiv`).

## Fixed AST inside fixed carrier

`FixedAST.incl S A : FixedAST S A ⥤ CarrierObj S` sends an inclusion to the
identity AST map.  It is faithful but not full: sound non-identity AST maps
`A → A` exist (`FixedAST.incl_not_full`).  Its image is exactly the
identity-on-AST morphisms (`FixedAST.incl_map_of_ast_eq_id`).
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u v

namespace ParseAST

/-- A parser with its carrier and AST types. -/
structure Obj : Type (max (u + 1) (v + 1)) where
  /-- The carrier type. -/
  S : Type u
  /-- The AST type. -/
  A : Type v
  /-- The parser. -/
  rel : ParseAST S A

/-- A functional square between parsers. -/
@[ext] structure Hom (X Y : Obj.{u, v}) : Type (max u v) where
  /-- The carrier function. -/
  carrier : X.S → Y.S
  /-- The AST function. -/
  ast : X.A → Y.A
  /-- Every source parse is carried to a target parse. -/
  sound : ∀ ⦃s a⦄, X.rel s a → Y.rel (carrier s) (ast a)

instance instCategoryObj : Category.{max u v} Obj.{u, v} where
  Hom := Hom
  id X := ⟨id, id, fun _ _ h => h⟩
  comp f g := ⟨g.carrier ∘ f.carrier, g.ast ∘ f.ast, fun _ _ h => g.sound (f.sound h)⟩

/-- The square from the precomposed parser to the original one. -/
def cartesian {S S' : Type u} {A : Type v} (σ : S → S') (T : ParseAST S' A) :
    (⟨S, A, precomp σ T⟩ : Obj) ⟶ ⟨S', A, T⟩ :=
  ⟨σ, id, fun _ _ h => h⟩

/-- Forget a parser to its carrier. -/
def carrierFunctor : Obj.{u, v} ⥤ Type u where
  obj X := X.S
  map f := TypeCat.ofHom f.carrier

/-- Forget a parser to its AST type. -/
def astFunctor : Obj.{u, v} ⥤ Type v where
  obj X := X.A
  map f := TypeCat.ofHom f.ast

/-- Parsers from a fixed carrier. -/
structure CarrierObj (S : Type u) : Type (max u (v + 1)) where
  /-- The AST type. -/
  A : Type v
  /-- The parser. -/
  rel : ParseAST S A

/-- A sound AST map at a fixed carrier. -/
@[ext] structure CarrierObj.Hom {S : Type u} (X Y : CarrierObj.{u, v} S) : Type v where
  /-- The AST function. -/
  ast : X.A → Y.A
  /-- Every source parse is carried to a target parse at the same carrier value. -/
  sound : Sound X.rel Y.rel ast

namespace CarrierObj

variable (S : Type u)

instance instCategory : Category.{v} (CarrierObj.{u, v} S) where
  Hom := Hom
  id X := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.ast ∘ f.ast, fun _ _ h => g.sound (f.sound h)⟩

/-- Fixed-carrier parsers as functional squares with identity carrier map. -/
def incl : CarrierObj.{u, v} S ⥤ Obj.{u, v} where
  obj X := ⟨S, X.A, X.rel⟩
  map f := ⟨id, f.ast, f.sound⟩

end CarrierObj

/-- The identity-on-carrier subcategory of `Obj` on objects with carrier `S`. -/
def IdCarrier (S : Type u) : Type (max u (v + 1)) := CarrierObj.{u, v} S

namespace IdCarrier

variable {S : Type u}

/-- Morphisms of the identity-on-carrier subcategory: squares with carrier `id`. -/
def Hom (X Y : IdCarrier.{u, v} S) : Type (max u v) :=
  { f : (CarrierObj.incl S).obj X ⟶ (CarrierObj.incl S).obj Y // f.carrier = id }

instance instCategory : Category.{max u v} (IdCarrier.{u, v} S) where
  Hom := Hom
  id X := ⟨𝟙 ((CarrierObj.incl S).obj X), rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change g.1.carrier ∘ f.1.carrier = id
    rw [f.2, g.2]; rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (S)

/-- The inclusion of the identity-on-carrier subcategory. -/
def ι : IdCarrier.{u, v} S ⥤ Obj.{u, v} where
  obj X := (CarrierObj.incl S).obj X
  map f := f.1

/-- From identity-carrier squares back to sound AST maps. -/
def toCarrierObj : IdCarrier.{u, v} S ⥤ CarrierObj.{u, v} S where
  obj X := X
  map {X Y} f := ⟨f.1.ast, fun s a h => by
    have := f.1.sound h
    rw [f.2] at this
    exact this⟩

end IdCarrier

/-- Sound AST maps as identity-carrier squares. -/
def CarrierObj.toIdCarrier (S : Type u) : CarrierObj.{u, v} S ⥤ IdCarrier.{u, v} S where
  obj X := X
  map f := ⟨(CarrierObj.incl S).map f, rfl⟩

end ParseAST

namespace FixedAST

/-- Fixed-AST inclusions as identity AST maps at a fixed carrier. -/
def incl (S : Type u) (A : Type v) : FixedAST S A ⥤ ParseAST.CarrierObj.{u, v} S where
  obj X := ⟨A, X.rel⟩
  map f := ⟨id, fun s a h => leOfHom f s a h⟩

end FixedAST

end Silmaril.Formats.Parser
