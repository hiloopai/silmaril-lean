module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Categories of JSON variants and JSON formats (`Silmaril.Formats.JsonQuery.Category`)

Fix a type of queries `Q` (for example RFC 6901 pointers, singular JSON paths or `jq`
paths) and a type of query observations `O` (for example
`Except JsonPointer.ResolveError Json.Tree.Rfc`). Both are parameters shared by every
object below; nothing here depends on what they are.

* A **JSON variant** `JsonVariant Q O` is an AST carrier `Ast` with a denotation
  `denote : Ast → Q → O` answering every query on every document.
* A **variant morphism** `X ⟶ Y` is an AST translation `onAst : X.Ast → Y.Ast` that
  preserves the answer to every query: `Y.denote (onAst a) q = X.denote a q`.
* A **JSON format** `JsonFormat Q O` is a byte carrier `Bytes`, a variant, and a partial
  decoder `decode : Bytes → Option variant.Ast`.
* A **format morphism** `F ⟶ G` is a byte translation `onBytes`, a variant morphism
  `onVariant`, and the commuting decoding square
  `G.decode (onBytes b) = (F.decode b).map onVariant.onAst`. Because the right-hand side
  is an `Option.map`, the square preserves decode success and failure in both directions.

When `Q`, `O` and the AST carriers share a universe, `JsonVariant.semanticsEquiv` identifies
the category of variants with Mathlib's slice category `Over (Q → O)` of types.

Every format induces a byte-level interpreter `JsonFormat.interpret : Bytes → Option (Q → O)`;
format morphisms commute with it (`JsonFormat.Hom.interpret_onBytes` in the theorem header).

## Decode errors

A decoder is `Bytes → Option Ast`: the only observable decode error is failure (`none`).
Diagnostic payloads such as `JsonQuery.JsonDocError` are deliberately forgotten
(`Except.toOption`), so a morphism may relate decoders that report failures differently
but must match exactly which inputs fail. Query-time errors are not decode errors: they
belong to the observation type `O` and are preserved by variant morphisms.

Categories use Mathlib's `CategoryTheory.Category`; laws, extensionality, functors and
the commutation theorems are in `Silmaril.Formats.JsonQuery.Category.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery

open CategoryTheory

universe uq uo v w

/-! ## JSON variants -/

/-- A JSON variant: an AST carrier with a denotation answering every query `Q` with an
observation `O`. -/
structure JsonVariant (Q : Type uq) (O : Type uo) where
  /-- The abstract syntax trees of this variant. -/
  Ast : Type v
  /-- The answer to each query on each AST. -/
  denote : Ast → Q → O

namespace JsonVariant

variable {Q : Type uq} {O : Type uo}

/-- An AST translation preserving the answer to every query. -/
structure Hom (X Y : JsonVariant.{uq, uo, v} Q O) where
  /-- The underlying AST translation. -/
  onAst : X.Ast → Y.Ast
  /-- Translation preserves the denotation of every query. -/
  denote_onAst : ∀ a q, Y.denote (onAst a) q = X.denote a q

/-- The identity translation. -/
def Hom.id (X : JsonVariant.{uq, uo, v} Q O) : Hom X X := ⟨fun a => a, fun _ _ => rfl⟩

/-- Composition of translations, in diagrammatic order. -/
def Hom.comp {X Y Z : JsonVariant.{uq, uo, v} Q O} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun a => g.onAst (f.onAst a), fun a q => (g.denote_onAst _ q).trans (f.denote_onAst a q)⟩

instance category : CategoryTheory.Category.{v} (JsonVariant.{uq, uo, v} Q O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The AST carrier, as a functor to types. -/
def ast : JsonVariant.{uq, uo, v} Q O ⥤ Type v where
  obj X := X.Ast
  map f := TypeCat.ofHom f.onAst

/-- Pull a variant back along any AST map: the denotation is precomposed. -/
def comap (X : JsonVariant.{uq, uo, v} Q O) {A : Type v} (f : A → X.Ast) :
    JsonVariant.{uq, uo, v} Q O :=
  ⟨A, fun a q => X.denote (f a) q⟩

/-- The pulled-back variant maps into the original one along `f`. -/
def comapHom (X : JsonVariant.{uq, uo, v} Q O) {A : Type v} (f : A → X.Ast) :
    X.comap f ⟶ X :=
  ⟨f, fun _ _ => rfl⟩

/-! ### Semantics: variants are the slice of types over `Q → O`

When queries, observations and ASTs share a universe, a variant is exactly an object of
Mathlib's `Over (Q → O)` in `Type uq`, and a variant morphism exactly a morphism there. -/

section Semantics

variable {Q O : Type uq}

/-- The checked semantics functor: a variant is its denotation, as an object over `Q → O`. -/
def semantics : JsonVariant.{uq, uq, uq} Q O ⥤ Over (Q → O) where
  obj X := Over.mk (TypeCat.ofHom X.denote)
  map f := Over.homMk (TypeCat.ofHom f.onAst) (by ext a q; exact f.denote_onAst a q)

/-- Read an object over `Q → O` as a variant. -/
def ofOver : Over (Q → O) ⥤ JsonVariant.{uq, uq, uq} Q O where
  obj Z := ⟨Z.left, fun a => Z.hom a⟩
  map f := ⟨f.left, fun a q => by rw [← Over.w f]; rfl⟩

/-- Variants and their morphisms are the slice category `Type uq / (Q → O)`. -/
def semanticsEquiv : JsonVariant.{uq, uq, uq} Q O ≌ Over (Q → O) where
  functor := semantics
  inverse := ofOver
  unitIso := NatIso.ofComponents
    (fun _ => ⟨⟨fun a => a, fun _ _ => rfl⟩, ⟨fun a => a, fun _ _ => rfl⟩, rfl, rfl⟩)
    (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun Z => Over.isoMk (Iso.refl Z.left) rfl) (fun _ => rfl)
  functor_unitIso_comp _ := rfl

end Semantics

end JsonVariant

/-! ## JSON formats -/

/-- A JSON format: a byte carrier, a JSON variant and a partial decoder. -/
structure JsonFormat (Q : Type uq) (O : Type uo) where
  /-- The concrete inputs (bytes, text, or any other serialization). -/
  Bytes : Type w
  /-- The variant whose ASTs the decoder produces. -/
  variant : JsonVariant.{uq, uo, v} Q O
  /-- Decoding; `none` is the only observable decode error. -/
  decode : Bytes → Option variant.Ast

namespace JsonFormat

variable {Q : Type uq} {O : Type uo}

/-- The byte-level interpreter of a format: decode, then answer every query. -/
def interpret (F : JsonFormat.{uq, uo, v, w} Q O) (b : F.Bytes) : Option (Q → O) :=
  (F.decode b).map F.variant.denote

/-- Answer one query on raw input; `none` means the input did not decode. -/
def query (F : JsonFormat.{uq, uo, v, w} Q O) (b : F.Bytes) (q : Q) : Option O :=
  (F.decode b).map (fun a => F.variant.denote a q)

/-- A byte translation and a variant morphism making the decoding square commute. -/
structure Hom (F G : JsonFormat.{uq, uo, v, w} Q O) where
  /-- The byte translation. -/
  onBytes : F.Bytes → G.Bytes
  /-- The AST translation, which preserves every query answer. -/
  onVariant : F.variant ⟶ G.variant
  /-- The decoding square; it also preserves decode success and failure. -/
  decode_onBytes : ∀ b, G.decode (onBytes b) = (F.decode b).map onVariant.onAst

/-- The identity format morphism. -/
def Hom.id (F : JsonFormat.{uq, uo, v, w} Q O) : Hom F F :=
  ⟨fun b => b, 𝟙 F.variant, fun _ => Option.map_id'.symm⟩

/-- Composition of format morphisms, in diagrammatic order. -/
def Hom.comp {F G H : JsonFormat.{uq, uo, v, w} Q O} (f : Hom F G) (g : Hom G H) : Hom F H :=
  ⟨fun b => g.onBytes (f.onBytes b), f.onVariant ≫ g.onVariant, fun b => by
    rw [g.decode_onBytes, f.decode_onBytes, Option.map_map]; rfl⟩

instance category : CategoryTheory.Category.{max v w} (JsonFormat.{uq, uo, v, w} Q O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The forgetful functor from formats to their variants. -/
def toVariant : JsonFormat.{uq, uo, v, w} Q O ⥤ JsonVariant.{uq, uo, v} Q O where
  obj F := F.variant
  map f := f.onVariant

/-- The byte carrier, as a functor to types. -/
def bytes : JsonFormat.{uq, uo, v, w} Q O ⥤ Type w where
  obj F := F.Bytes
  map f := TypeCat.ofHom f.onBytes

/-- Precompose a format with a byte map (for example UTF-8 encoding of text). -/
def comap (F : JsonFormat.{uq, uo, v, w} Q O) {B : Type w} (g : B → F.Bytes) :
    JsonFormat.{uq, uo, v, w} Q O :=
  ⟨B, F.variant, fun b => F.decode (g b)⟩

/-- The precomposed format maps into the original one along the byte map. -/
def comapHom (F : JsonFormat.{uq, uo, v, w} Q O) {B : Type w} (g : B → F.Bytes) :
    F.comap g ⟶ F :=
  ⟨g, 𝟙 F.variant, fun _ => Option.map_id'.symm⟩

/-- Postcompose a format's decoder with a variant morphism (same bytes, translated ASTs). -/
def map (F : JsonFormat.{uq, uo, v, w} Q O) {Y : JsonVariant.{uq, uo, v} Q O}
    (h : F.variant ⟶ Y) : JsonFormat.{uq, uo, v, w} Q O :=
  ⟨F.Bytes, Y, fun b => (F.decode b).map h.onAst⟩

/-- A format maps into its postcomposition along the identity on bytes. -/
def mapHom (F : JsonFormat.{uq, uo, v, w} Q O) {Y : JsonVariant.{uq, uo, v} Q O}
    (h : F.variant ⟶ Y) : F ⟶ F.map h :=
  ⟨fun b => b, h, fun _ => rfl⟩

end JsonFormat

end Silmaril.Formats.JsonQuery
