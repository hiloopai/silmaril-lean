module

public import Silmaril.Formats.Parser.Span.Defs
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

/-!
# Categories of witness-carrying parsers

A witness-carrying parser `ParseCST S A` (see `Silmaril.Formats.Parser.Span.Defs`)
is a type of concrete syntax trees with projections to the carrier `S` and the
AST `A`.  This module puts three categories on such parsers.  Every morphism is
covariant and carries an explicit map of trees commuting with the projections.

* `ParseCST S A`: fixed carrier and fixed AST.  Homs are span morphisms.
* `ParseCSTOver S`: fixed carrier, changing AST.  Homs are an AST map `ast` and a
  tree map `cst` with `yield ∘ cst = yield` and `ast ∘ cst = ast ∘ ast`.
* `ParseCSTTotal`: changing carrier and AST.  Homs are a carrier map `src`, an AST
  map `ast` and a tree map `cst` commuting with both projections.

`ParseCST.toOver` and `ParseCSTOver.toTotal` include each category in the next
with identity maps on the fixed endpoint.  `ParseCSTOver.CarrierIdSub S` is the
identity-on-carrier subcategory of `ParseCSTTotal` at `S`, and
`ParseCST.AstIdSub S A` is the identity-on-AST subcategory of `ParseCSTOver S`
at `A`.  The theorem module proves that each is isomorphic (not only equivalent)
to the smaller category: the comparison functors compose to identity functors on
the nose.

The carriers `Bytes`, `String` and `Nat` have named specializations.  For the
`Bytes` carrier, erasure lands in the relational interface of
`Silmaril.Formats.Parser.Defs`: `ParseCST.eraseFixed` maps to the fixed-AST
category `FixedObj A`, and `ParseCSTOver.eraseObj` maps to `ParserObj`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory
open Silmaril.Formats.Tokenization

universe u

/-! ## Fixed carrier, changing AST -/

/-- A witness-carrying parser over a fixed carrier `S`, with its AST type as data. -/
structure ParseCSTOver (S : Type u) : Type (u + 1) where
  /-- The abstract syntax type. -/
  AST : Type u
  /-- The witness-carrying parser from `S` to `AST`. -/
  cst : ParseCST S AST

namespace ParseCSTOver

variable {S : Type u}

/-- A morphism over a fixed carrier: an AST map and a tree map, with the tree map
preserving the yield and lying over the AST map. -/
@[ext] structure Hom (X Y : ParseCSTOver S) : Type u where
  /-- The AST map. -/
  ast : X.AST → Y.AST
  /-- The map of concrete syntax trees. -/
  cst : X.cst.Cst → Y.cst.Cst
  yield_cst : ∀ c, Y.cst.yield (cst c) = X.cst.yield c
  ast_cst : ∀ c, Y.cst.ast (cst c) = ast (X.cst.ast c)

instance category : Category (ParseCSTOver S) where
  Hom := Hom
  id _ := ⟨fun a => a, fun c => c, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨fun a => g.ast (f.ast a), fun c => g.cst (f.cst c),
    fun c => (g.yield_cst _).trans (f.yield_cst c),
    fun c => (g.ast_cst _).trans (congrArg g.ast (f.ast_cst c))⟩

@[ext] theorem hom_ext {X Y : ParseCSTOver S} {f g : X ⟶ Y} (ha : f.ast = g.ast)
    (hc : f.cst = g.cst) : f = g :=
  Hom.ext ha hc

end ParseCSTOver

/-! ## Changing carrier and AST -/

/-- A witness-carrying parser with its carrier and AST types as data. -/
structure ParseCSTTotal : Type (u + 1) where
  /-- The carrier type of inputs. -/
  Src : Type u
  /-- The abstract syntax type. -/
  AST : Type u
  /-- The witness-carrying parser from `Src` to `AST`. -/
  cst : ParseCST Src AST

namespace ParseCSTTotal

/-- A morphism with maps on the carrier, the AST and the trees, the tree map lying
over both endpoint maps. -/
@[ext] structure Hom (X Y : ParseCSTTotal.{u}) : Type u where
  /-- The carrier map. -/
  src : X.Src → Y.Src
  /-- The AST map. -/
  ast : X.AST → Y.AST
  /-- The map of concrete syntax trees. -/
  cst : X.cst.Cst → Y.cst.Cst
  yield_cst : ∀ c, Y.cst.yield (cst c) = src (X.cst.yield c)
  ast_cst : ∀ c, Y.cst.ast (cst c) = ast (X.cst.ast c)

instance category : Category ParseCSTTotal.{u} where
  Hom := Hom
  id _ := ⟨fun s => s, fun a => a, fun c => c, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨fun s => g.src (f.src s), fun a => g.ast (f.ast a), fun c => g.cst (f.cst c),
    fun c => (g.yield_cst _).trans (congrArg g.src (f.yield_cst c)),
    fun c => (g.ast_cst _).trans (congrArg g.ast (f.ast_cst c))⟩

@[ext] theorem hom_ext {X Y : ParseCSTTotal.{u}} {f g : X ⟶ Y} (hs : f.src = g.src)
    (ha : f.ast = g.ast) (hc : f.cst = g.cst) : f = g :=
  Hom.ext hs ha hc

/-- Canonical relation spans are functorial in both endpoint functions. -/
def ofRelHom {S S' A A' : Type u} (σ : S → S') (f : A → A') {R : S → A → Prop}
    {R' : S' → A' → Prop} (h : ∀ s a, R s a → R' (σ s) (f a)) :
    (⟨S, A, ParseCST.ofRel R⟩ : ParseCSTTotal) ⟶ ⟨S', A', ParseCST.ofRel R'⟩ :=
  ⟨σ, f, ParseCST.ofRelMapEnds σ f h, fun _ => rfl, fun _ => rfl⟩

end ParseCSTTotal

/-! ## Inclusions -/

namespace ParseCST

variable {S A : Type u}

/-- View a fixed-AST parser as a parser over its carrier. -/
def toOverObj (X : ParseCST S A) : ParseCSTOver S := ⟨A, X⟩

/-- Include fixed-(carrier, AST) parsers with identity AST maps. -/
def toOver (S A : Type u) : ParseCST S A ⥤ ParseCSTOver S where
  obj := toOverObj
  map f := ⟨fun a => a, f.map, f.yield_map, f.ast_map⟩

end ParseCST

namespace ParseCSTOver

variable {S : Type u}

/-- View a fixed-carrier parser as a parser with variable carrier. -/
def toTotalObj (X : ParseCSTOver S) : ParseCSTTotal := ⟨S, X.AST, X.cst⟩

/-- Include fixed-carrier parsers with identity carrier maps. -/
def toTotal (S : Type u) : ParseCSTOver S ⥤ ParseCSTTotal where
  obj := toTotalObj
  map f := ⟨fun s => s, f.ast, f.cst, f.yield_cst, f.ast_cst⟩

/-- The morphisms of `ParseCSTTotal` between parsers on carrier `S`
whose carrier map is the identity. -/
def carrierId (S : Type u) : MorphismProperty (InducedCategory ParseCSTTotal (toTotalObj (S := S))) :=
  fun _ _ f => f.hom.src = id

instance (S : Type u) : (carrierId S).IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change (fun s => g.hom.src (f.hom.src s)) = id
    exact funext fun s => (congrFun (hg : g.hom.src = id) _).trans (congrFun (hf : f.hom.src = id) s)

/-- The identity-on-carrier subcategory of `ParseCSTTotal` at carrier `S`: objects are
the parsers with carrier `S` and homs are the morphisms whose carrier map is `id`. -/
abbrev CarrierIdSub (S : Type u) : Type (u + 1) := WideSubcategory (carrierId S)

/-- From fixed-carrier parsers to the identity-on-carrier subcategory. -/
def toCarrierIdSub (S : Type u) : ParseCSTOver S ⥤ CarrierIdSub S where
  obj X := ⟨X⟩
  map f := ⟨⟨(toTotal S).map f⟩, rfl⟩

/-- From the identity-on-carrier subcategory back to fixed-carrier parsers. -/
def ofCarrierIdSub (S : Type u) : CarrierIdSub S ⥤ ParseCSTOver S where
  obj X := X.obj
  map {X Y} f := ⟨f.hom.hom.ast, f.hom.hom.cst, fun c => (f.hom.hom.yield_cst c).trans
    (congrFun f.property _), f.hom.hom.ast_cst⟩

end ParseCSTOver

namespace ParseCST

/-- The morphisms of `ParseCSTOver S` between parsers with AST `A` whose AST map
is the identity. -/
def astId (S A : Type u) :
    MorphismProperty (InducedCategory (ParseCSTOver S) (toOverObj (S := S) (A := A))) :=
  fun _ _ f => f.hom.ast = id

instance (S A : Type u) : (astId S A).IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change (fun a => g.hom.ast (f.hom.ast a)) = id
    exact funext fun a => (congrFun (hg : g.hom.ast = id) _).trans (congrFun (hf : f.hom.ast = id) a)

/-- The identity-on-AST subcategory of `ParseCSTOver S` at AST `A`. -/
abbrev AstIdSub (S A : Type u) : Type (u + 1) := WideSubcategory (astId S A)

/-- From fixed-(carrier, AST) parsers to the identity-on-AST subcategory. -/
def toAstIdSub (S A : Type u) : ParseCST S A ⥤ AstIdSub S A where
  obj X := ⟨X⟩
  map f := ⟨⟨(toOver S A).map f⟩, rfl⟩

/-- From the identity-on-AST subcategory back to fixed-(carrier, AST) parsers. -/
def ofAstIdSub (S A : Type u) : AstIdSub S A ⥤ ParseCST S A where
  obj X := X.obj
  map {X Y} f := ⟨f.hom.hom.cst, f.hom.hom.yield_cst, fun c => (f.hom.hom.ast_cst c).trans
    (congrFun f.property _)⟩

/-! ## Erasure at fixed endpoints -/

end ParseCST

/-- Relations between fixed endpoints under inclusion.  The wrapper keeps the order
category separate from Mathlib's pointwise category on function types. -/
@[ext] structure SupportRel (S A : Type u) : Type u where
  /-- Wrap a relation. -/
  ofFun ::
  /-- The underlying relation. -/
  rel : S → A → Prop

instance SupportRel.partialOrder (S A : Type u) : PartialOrder (SupportRel S A) :=
  PartialOrder.lift SupportRel.rel fun _ _ => SupportRel.ext

namespace ParseCST

/-- Erasure at fixed endpoints: a span goes to its support and a span morphism to
the inclusion of supports. -/
def erase (S A : Type u) : ParseCST S A ⥤ SupportRel S A where
  obj X := ⟨support X⟩
  map f := homOfLE (support_mono f)

/-- Canonical relation spans at fixed endpoints, functorial in inclusions. -/
def canonical (S A : Type u) : SupportRel S A ⥤ ParseCST S A where
  obj R := ofRel R.rel
  map h := ofRelMap (leOfHom h)

end ParseCST

/-! ## Carrier specializations -/

/-- Witness-carrying parsers from byte strings. -/
abbrev BytesCST (A : Type) : Type 1 := ParseCST Bytes A
/-- Witness-carrying parsers from strings. -/
abbrev StringCST (A : Type) : Type 1 := ParseCST String A
/-- Witness-carrying parsers from natural numbers. -/
abbrev NatCST (A : Type) : Type 1 := ParseCST Nat A

/-- Byte-string parsers with changing AST. -/
abbrev BytesCSTOver : Type 1 := ParseCSTOver Bytes
/-- String parsers with changing AST. -/
abbrev StringCSTOver : Type 1 := ParseCSTOver String
/-- Natural-number parsers with changing AST. -/
abbrev NatCSTOver : Type 1 := ParseCSTOver Nat

namespace ParseCST

variable {A : Type}

/-- For byte strings, erasure lands in the fixed-AST relational category of
`Silmaril.Formats.Parser.Defs`; witness homs go to its inclusion homs. -/
def eraseFixed (A : Type) : @Functor (ParseCST Bytes A) _ (FixedObj A) (fixedCategory A) where
  obj X := support X
  map f := ⟨fun {b a} h => support_mono f b a h, ⟨⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end ParseCST

namespace ParseCSTOver

/-- For byte strings with changing AST, erasure lands in `ParserObj`: the AST map of
a witness morphism is sound for the supports. -/
def eraseObj : ParseCSTOver Bytes ⥤ ParserObj.{0} where
  obj X := ⟨X.AST, ParseCST.support X.cst⟩
  map f := ⟨f.ast, fun {_ _} ⟨c, hy, ha⟩ =>
    ⟨f.cst c, (f.yield_cst c).trans hy, (f.ast_cst c).trans (congrArg f.ast ha)⟩⟩

end ParseCSTOver

end Silmaril.Formats.Parser
