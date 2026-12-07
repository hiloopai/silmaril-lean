module

public import Silmaril.Formats.Tokenization.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Order.CompleteLattice.Basic

@[expose] public section

/-!
# Relational parsers from bytes to abstract syntax

`ParseRel A` is the most general parser interface in this module.  A relation
`R b a` says that the complete byte string `b` has `a` as one of its parses.
The relation deliberately permits ambiguity, rejection, and multiple spellings
for one AST.  Function-valued and `Option`-valued parsers embed through
`total` and `partial`.

`add` admits both relations.  `fallback` admits the second relation only at
inputs rejected by the first, so an already nonempty parse set is unchanged.
`map` is the direct image along an AST map.  Its `Exact` law states equality
with that direct image and its `Sound` and `Complete` halves can be supplied
independently by format-specific implementations.

`ParserObj.Hom` always carries a total AST function.  The predicates
`NonemptyPreserving` and `ExactOnAccepted` describe useful strengths for such
maps.  Their wide subcategories are exposed by the theorem module after the
identity and composition laws have been proved.

Relational AST maps are represented by `AstRel`.  `relMap` and `relComp` use
existential direct images and relational composition.  `AstTotal` is the
condition that makes every nonempty source parse set have a nonempty image.

The general category has AST-changing morphisms.  `FixedObj A` is the
identity-on-AST subcategory: its homs are exactly pointwise inclusion, and it
inherits the complete lattice of relations on `A`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory
open Silmaril.Formats.Tokenization

universe u v

variable {AST AST' AST'' : Type u}

abbrev ParseRel (AST : Type u) := Bytes → AST → Prop

/-- The set of ASTs admitted by a relation for one complete byte string. -/
def parses (R : ParseRel AST) (bytes : Bytes) : Set AST := {ast | R bytes ast}

/-- A byte string has at least one parse. -/
def accepts (R : ParseRel AST) (bytes : Bytes) : Prop := (parses R bytes).Nonempty

/-- A relation is functional when each byte string has at most one AST parse. -/
def Functional (R : ParseRel AST) : Prop :=
  ∀ ⦃bytes ast ast'⦄, R bytes ast → R bytes ast' → ast = ast'

/-- A relation is total when every byte string has a parse. -/
def Total (R : ParseRel AST) : Prop := ∀ bytes, accepts R bytes

/-- A relation is the graph of a total function. -/
def total (parse : Bytes → AST) : ParseRel AST := fun bytes ast => parse bytes = ast

/-- Named embedding of a total function into the relational parser interface. -/
abbrev ofTotal (parse : Bytes → AST) : ParseRel AST := total parse

/-- A relation is the graph of a partial function. -/
def partialParser (parse : Bytes → Option AST) : ParseRel AST :=
  fun bytes ast => parse bytes = some ast

/-- Named embedding of a partial function into the relational parser interface. -/
abbrev ofPartial (parse : Bytes → Option AST) : ParseRel AST := partialParser parse

/-- The canonical parser whose AST is the input bytes themselves. -/
def identity : ParseRel Bytes := fun bytes ast => bytes = ast

/-- Explicit name for the canonical bytes-to-bytes parser. -/
abbrev identityBytes : ParseRel Bytes := identity

/-- Admit every parse admitted by either relation. -/
def add (R S : ParseRel AST) : ParseRel AST := fun bytes ast => R bytes ast ∨ S bytes ast

/-- Add `S` only at byte strings where `R` has no parse. -/
def fallback (R S : ParseRel AST) : ParseRel AST :=
  fun bytes ast => R bytes ast ∨ (¬ accepts R bytes ∧ S bytes ast)

/-- Push a relation along an AST map. -/
def map (f : AST → AST') (R : ParseRel AST) : ParseRel AST' :=
  fun bytes ast' => ∃ ast, R bytes ast ∧ f ast = ast'

/-- Every source parse is carried to a target parse by an AST map. -/
def Sound (R : ParseRel AST) (S : ParseRel AST') (f : AST → AST') : Prop :=
  ∀ ⦃bytes ast⦄, R bytes ast → S bytes (f ast)

/-- Every target parse is the image of a source parse by an AST map. -/
def Complete (R : ParseRel AST) (S : ParseRel AST') (f : AST → AST') : Prop :=
  ∀ ⦃bytes ast'⦄, S bytes ast' → ∃ ast, R bytes ast ∧ f ast = ast'

/-- The target relation is exactly the direct image of the source relation. -/
def Exact (R : ParseRel AST) (S : ParseRel AST') (f : AST → AST') : Prop :=
  ∀ bytes ast', S bytes ast' ↔ ∃ ast, R bytes ast ∧ f ast = ast'

/-! ## AST-changing parser category -/

structure ParserObj where
  AST : Type u
  parse : ParseRel AST

namespace ParserObj

@[ext] structure Hom (X Y : ParserObj) where
  ast : X.AST → Y.AST
  preserves : Sound X.parse Y.parse ast

instance : Category ParserObj where
  Hom := Hom
  id _ := ⟨id, fun {_bytes _ast} h => h⟩
  comp f g := ⟨g.ast ∘ f.ast, fun {_bytes _ast} h => g.preserves (f.preserves h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def mapHom {X Y : ParserObj} (f : X.AST → Y.AST) (h : Sound X.parse Y.parse f) : X ⟶ Y :=
  ⟨f, h⟩

@[simp] theorem comp_ast {X Y Z : ParserObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ast = g.ast ∘ f.ast := rfl

end ParserObj

/-! ## Strengths of total AST-map morphisms -/

/-- A parser morphism preserves acceptance on every source-accepted byte string. -/
def NonemptyPreserving {X Y : ParserObj} (_f : X ⟶ Y) : Prop :=
  ∀ bytes, accepts X.parse bytes → accepts Y.parse bytes

/-- On every accepted source input, the target parse set is exactly the AST image. -/
def ExactOnAccepted {X Y : ParserObj} (f : X ⟶ Y) : Prop :=
  ∀ bytes, accepts X.parse bytes → parses Y.parse bytes = f.ast '' parses X.parse bytes

/-- A target is the failure-only extension of two fixed-AST relations. -/
def FallbackExtension (R S T : ParseRel AST) : Prop := T = fallback R S

/-- A relational AST map. -/
abbrev AstRel (A B : Type u) := A → B → Prop

/-- Direct image of a parser relation along a relational AST map. -/
def relMap (m : AstRel AST AST') (R : ParseRel AST) : ParseRel AST' :=
  fun bytes ast' => ∃ ast, R bytes ast ∧ m ast ast'

/-- Relational composition, with the middle AST existential. -/
def relComp (m : AstRel AST AST') (n : AstRel AST' AST'') : AstRel AST AST'' :=
  fun ast ast'' => ∃ ast', m ast ast' ∧ n ast' ast''

/-- Every source AST has an image under a relational AST map. -/
def AstTotal (m : AstRel AST AST') : Prop := ∀ ast, ∃ ast', m ast ast'

/-- A relational image is nonempty on every accepted source input. -/
def RelNonemptyPreserving (m : AstRel AST AST') (R : ParseRel AST) : Prop :=
  ∀ bytes, accepts R bytes → accepts (relMap m R) bytes

/-- The identity relational AST map. -/
def relId : AstRel AST AST := fun ast ast' => ast = ast'

def relEmpty : AstRel AST AST' := fun _ _ => False

/-! ## Format-agnostic functor and fixed-category inclusion

`ParserObj` is a format-agnostic category of parser contracts.  A concrete
format can package its recognition relation as `ParserObj.parse`, then prove
`Sound`, `Complete`, or `Exact` against a format-specific grammar relation.
This is compatible with `Silmaril.Formats.SyntaxRel` and with the existing
tokenization institution, but this module does not define an institution or
claim a satisfaction condition.
-/

/-- Forget a parser object to its AST type. -/
def astFunctor : ParserObj ⥤ Type u where
  obj X := X.AST
  map f := TypeCat.ofHom f.ast


/-! ## Fixed-AST subcategory and lattice -/

abbrev FixedObj (AST : Type u) := ParseRel AST

/-- The fixed-AST relations inherit the pointwise complete lattice on `Prop`.
This named value makes the lattice available to APIs that avoid typeclass search. -/
@[instance_reducible] def fixedCompleteLattice (AST : Type u) : CompleteLattice (FixedObj AST) := inferInstance

@[ext] structure FixedHom {AST : Type u} (R S : FixedObj AST) where
  preserves : ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast
  marker : PUnit

instance {AST : Type u} {R S : FixedObj AST} : Subsingleton (FixedHom R S) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

instance fixedCategory (AST : Type u) : Category (FixedObj AST) where
  Hom := fun R S => FixedHom R S
  id _ := ⟨fun {_bytes _ast} h => h, ⟨⟩⟩
  comp := fun {X Y Z} (f : FixedHom X Y) (g : FixedHom Y Z) =>
    ⟨fun {_bytes _ast} h => g.preserves (f.preserves h), ⟨⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _


/-- Include fixed-AST parser relations as parser objects with identity AST maps.
This functor is faithful on the fixed homs and is not full in `ParserObj`. -/
def fixedInclusion (AST : Type u) : (FixedObj AST) ⥤ ParserObj where
  obj R := ⟨AST, R⟩
  map f := ⟨id, f.preserves⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Wide subcategory predicates -/

def exactOnAcceptedProperty : MorphismProperty ParserObj :=
  fun _ _ f => ExactOnAccepted f

def nonemptyPreservingProperty : MorphismProperty ParserObj :=
  fun _ _ f => NonemptyPreserving f

end Silmaril.Formats.Parser
