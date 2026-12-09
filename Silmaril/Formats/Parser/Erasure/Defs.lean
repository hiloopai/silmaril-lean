module

public import Silmaril.Formats.Parser.CST.Defs
public import Silmaril.Formats.Parser.Category.Defs
public import Silmaril.Formats.Parser.Span.Thms

@[expose] public section

/-!
# Erasure of witness-carrying parsers to relational parsers

This module connects the witness-carrying parsers of
`Silmaril.Formats.Parser.CST.Defs` (spans `S ← Cst → A`) to the relational parsers
of `Silmaril.Formats.Parser.Category.Defs` and `Silmaril.Formats.Parser.Lattice.Defs`
(relations `S → A → Prop`).  At each of three levels there are two functors:

* **erasure** (`erase…`) sends a span to its support `ParseCST.support`: `s` parses
  to `a` when some tree yields `s` and denotes `a`.  It keeps both endpoint maps
  of a morphism and forgets the tree map.
* **canonical span** (`canonical…`) sends a relation `R` to `ParseCST.ofRel R`,
  whose trees are the pairs satisfying `R`.  A sound square goes to the map of
  pairs along its endpoint functions (`ParseCST.ofRelMapEnds`).

| level | witness category | relational category | erasure | canonical span |
|---|---|---|---|---|
| changing carrier and AST | `ParseCSTTotal` | `ParseAST.Obj` | `ParseCSTTotal.erase` | `ParseCSTTotal.canonical` |
| fixed carrier `S` | `ParseCSTOver S` | `ParseAST.CarrierObj S` | `ParseCSTOver.erase S` | `ParseCSTOver.canonical S` |
| fixed carrier and AST | `ParseCST S A` | `FixedAST S A` | `ParseCST.eraseAST S A` | `ParseCST.canonicalAST S A` |

All morphisms are covariant in the endpoint functions, on both sides.  The theorem
module proves erasure left adjoint to the canonical span at each level, with
counit an isomorphism, so the canonical span is fully faithful and the relational
category is a reflective subcategory of the witness category.

At the fixed (carrier, AST) level, `ParseCST.erase S A` and `ParseCST.canonical S A`
of `Silmaril.Formats.Parser.CST.Defs` land in `SupportRel S A`, a separate name
for the same order.  `SupportRel.toFixedAST` and `FixedAST.toSupportRel` identify
the two categories, and the theorem module shows that the erasures agree under
them.

## Erasure of span isomorphism classes

`SpanClass.supportFunctor : SpanClass ⥤ RelCarrier` sends an isomorphism class of
spans `S ← Cst → A` to its common support, a relational arrow from `S` to `A`.
It is the identity on objects, and it is a functor because erasure sends the
identity span to `ParseAST.ident` and the fiber product to `ParseAST.comp`.  It
changes the arrows of the carrier category from spans to relations.  It is not the
carrier reindexing `FixedAST.carrierReindex`, which acts by pulling a fixed level
back along a relational carrier arrow.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

/-! ## Changing carrier and AST -/

namespace ParseCSTTotal

/-- The relational parser of a witness-carrying parser: its support, at the same
endpoints. -/
def eraseObj (X : ParseCSTTotal.{u}) : ParseAST.Obj.{u, u} :=
  ⟨X.Src, X.AST, ParseCST.support X.cst⟩

/-- A witness morphism erases to a sound square with the same endpoint functions. -/
theorem erase_sound {X Y : ParseCSTTotal.{u}} (f : X ⟶ Y) :
    ∀ ⦃s a⦄, ParseCST.support X.cst s a → ParseCST.support Y.cst (f.src s) (f.ast a) :=
  fun _ _ ⟨c, hy, ha⟩ =>
    ⟨f.cst c, (f.yield_cst c).trans (congrArg f.src hy), (f.ast_cst c).trans (congrArg f.ast ha)⟩

/-- Erasure with changing carrier and AST: the support, keeping both endpoint maps. -/
def erase : ParseCSTTotal.{u} ⥤ ParseAST.Obj.{u, u} where
  obj := eraseObj
  map f := ⟨f.src, f.ast, erase_sound f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical span of a relational parser, at the same endpoints. -/
def canonicalObj (X : ParseAST.Obj.{u, u}) : ParseCSTTotal.{u} :=
  ⟨X.S, X.A, ParseCST.ofRel X.rel⟩

/-- Canonical spans with changing carrier and AST: a sound square goes to the map of
pairs along its endpoint functions. -/
def canonical : ParseAST.Obj.{u, u} ⥤ ParseCSTTotal.{u} where
  obj := canonicalObj
  map f := ofRelHom f.carrier f.ast fun _ _ h => f.sound h
  map_id _ := rfl
  map_comp _ _ := rfl

end ParseCSTTotal

/-! ## Fixed carrier -/

namespace ParseCSTOver

variable (S : Type u)

/-- The relational parser of a fixed-carrier witness-carrying parser. -/
def eraseObj' (X : ParseCSTOver S) : ParseAST.CarrierObj.{u, u} S :=
  ⟨X.AST, ParseCST.support X.cst⟩

/-- Erasure over a fixed carrier: the support, keeping the AST map. -/
def erase : ParseCSTOver S ⥤ ParseAST.CarrierObj.{u, u} S where
  obj := eraseObj' S
  map f := ⟨f.ast, fun _ _ ⟨c, hy, ha⟩ =>
    ⟨f.cst c, (f.yield_cst c).trans hy, (f.ast_cst c).trans (congrArg f.ast ha)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical span of a fixed-carrier relational parser. -/
def canonicalObj (X : ParseAST.CarrierObj.{u, u} S) : ParseCSTOver S :=
  ⟨X.A, ParseCST.ofRel X.rel⟩

/-- Canonical spans over a fixed carrier: a sound AST map goes to the map of pairs
along it, with the identity on the carrier. -/
def canonical : ParseAST.CarrierObj.{u, u} S ⥤ ParseCSTOver S where
  obj := canonicalObj S
  map f := ⟨f.ast, ParseCST.ofRelMapEnds id f.ast fun _ _ h => f.sound h,
    fun _ => rfl, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end ParseCSTOver

/-! ## Fixed carrier and AST -/

namespace ParseCST

variable (S A : Type u)

/-- Erasure at fixed endpoints into the fixed level `FixedAST S A`. -/
def eraseAST : ParseCST S A ⥤ FixedAST S A where
  obj X := FixedAST.of (support X)
  map f := homOfLE (support_mono f)

/-- Canonical spans at fixed endpoints, from the fixed level `FixedAST S A`. -/
def canonicalAST : FixedAST S A ⥤ ParseCST S A where
  obj R := ofRel R.rel
  map h := ofRelMap (leOfHom h)

end ParseCST

/-- The fixed level `FixedAST S A` as the order `SupportRel S A` of the CST module. -/
def FixedAST.toSupportRel (S A : Type u) : FixedAST S A ⥤ SupportRel S A where
  obj R := ⟨R.rel⟩
  map h := homOfLE (leOfHom h)

/-- The order `SupportRel S A` of the CST module as the fixed level `FixedAST S A`. -/
def SupportRel.toFixedAST (S A : Type u) : SupportRel S A ⥤ FixedAST S A where
  obj R := FixedAST.of R.rel
  map h := homOfLE (leOfHom h)

/-! ## Erasure of span isomorphism classes -/

/-- Erase each isomorphism class of spans to its support: a functor from the
classifying category of the span bicategory to carriers with relational arrows. -/
def SpanClass.supportFunctor : SpanClass.{u} ⥤ RelCarrier.{u} where
  obj X := ⟨X.carrier⟩
  map f := ParseCST.IsoClass.support f
  map_id X := (SpanClass.support_id X).trans ParseAST.relId_eq_ident
  map_comp f g := (SpanClass.support_comp f g).trans (ParseAST.relComp_eq_comp _ _)

end Silmaril.Formats.Parser
