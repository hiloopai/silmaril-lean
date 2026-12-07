module

public import Silmaril.Formats.Parser.Defs
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Bicategory.Basic

@[expose] public section

/-!
# Witness-carrying parsers as spans

`ParseCST S A` models a parser from a carrier `S` to an abstract syntax `A` as a
type `Cst` of concrete syntax trees (parse witnesses) with two projections:
`yield : Cst → S` reads back the parsed input and `ast : Cst → A` abstracts the
tree.  This is a span `S ← Cst → A` of types.  Several trees may share the same
input and AST, so a `ParseCST` keeps witness multiplicities that the relational
interface `ParseRel` forgets.

`ParseCST.Hom X Y` is a morphism of spans over the fixed endpoints `S` and `A`:
a map of trees commuting with both projections.  It is covariant: a morphism
`X ⟶ Y` shows that every parse witnessed by `X` is witnessed by `Y`.  These are
the homs of the category on `ParseCST S A`, the category with fixed carrier and
fixed AST.

`ParseCST.comp X Y` composes `X : ParseCST S A` and `Y : ParseCST A B` by the
fiber product of trees over the intermediate endpoint `A`: a composite witness
is a pair of witnesses whose AST and yield agree.  `ParseCST.id A` is the
identity span.  `whiskerLeft`, `whiskerRight`, `associator`, `leftUnitor` and
`rightUnitor` are the remaining bicategory data; the laws and the `Bicategory`
instance are in the theorem module.

## Which structure this is

`SpanObj.bicategory` is a Mathlib `Bicategory`: the bicategory of spans of types,
with span morphisms as 2-cells.  It is not strict, because the associator and
unitors are isomorphisms of fiber products rather than equalities.
`SpanClass.category` is the ordinary category obtained by identifying isomorphic
spans.  Witness multiplicities survive there: isomorphic spans have equivalent tree
types.  Neither structure is a category of pro-objects (Mathlib's formal cofiltered
limits).

`support` erases witnesses to the relation `S → A → Prop`.  `ofRel R` is the
canonical span of a relation, whose trees are the pairs `{p : S × A // R p.1 p.2}`.
Every span factors through the canonical span of its support (`toOfRel`), and
maps into a canonical span are unique; the theorem module states the resulting
fixed-endpoint correspondence `(X ⟶ ofRel R) ≃ PLift (support X ≤ R)`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

/-- A parser from `S` to `A` with explicit concrete syntax trees: a span
`S ← Cst → A` of types. -/
structure ParseCST (S A : Type u) : Type (u + 1) where
  /-- Concrete syntax trees: the parse witnesses. -/
  Cst : Type u
  /-- The input a tree spells. -/
  yield : Cst → S
  /-- The abstract syntax a tree denotes. -/
  ast : Cst → A

namespace ParseCST

variable {S A B C : Type u}

/-- A morphism of spans over fixed endpoints: a map of trees preserving both
projections. -/
@[ext] structure Hom (X Y : ParseCST S A) : Type u where
  /-- The underlying map of concrete syntax trees. -/
  map : X.Cst → Y.Cst
  yield_map : ∀ c, Y.yield (map c) = X.yield c
  ast_map : ∀ c, Y.ast (map c) = X.ast c

/-- The category of witness-carrying parsers with fixed carrier and fixed AST. -/
instance category : Category (ParseCST S A) where
  Hom := Hom
  id _ := ⟨fun c => c, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨fun c => g.map (f.map c), fun c => (g.yield_map _).trans (f.yield_map c),
    fun c => (g.ast_map _).trans (f.ast_map c)⟩

@[ext] theorem hom_ext {X Y : ParseCST S A} {f g : X ⟶ Y} (h : f.map = g.map) : f = g :=
  Hom.ext h

@[simp] theorem id_map (X : ParseCST S A) (c : X.Cst) : (𝟙 X : X ⟶ X).map c = c := rfl

@[simp] theorem comp_map {X Y Z : ParseCST S A} (f : X ⟶ Y) (g : Y ⟶ Z) (c : X.Cst) :
    (f ≫ g).map c = g.map (f.map c) := rfl

/-- A span isomorphism from an equivalence of trees preserving both projections. -/
def isoMk {X Y : ParseCST S A} (e : X.Cst ≃ Y.Cst)
    (hy : ∀ c, Y.yield (e c) = X.yield c) (ha : ∀ c, Y.ast (e c) = X.ast c) : X ≅ Y where
  hom := ⟨e, hy, ha⟩
  inv := ⟨e.symm, fun c => by simpa using (hy (e.symm c)).symm,
    fun c => by simpa using (ha (e.symm c)).symm⟩
  hom_inv_id := hom_ext (funext e.symm_apply_apply)
  inv_hom_id := hom_ext (funext e.apply_symm_apply)

/-! ## Witness-preserving composition -/

/-- The identity span on `A`: every value is its own unique witness. -/
protected def id (A : Type u) : ParseCST A A := ⟨A, fun a => a, fun a => a⟩

/-- Compose by the fiber product of witnesses over the intermediate endpoint. -/
def comp (X : ParseCST S A) (Y : ParseCST A B) : ParseCST S B where
  Cst := {p : X.Cst × Y.Cst // X.ast p.1 = Y.yield p.2}
  yield p := X.yield p.1.1
  ast p := Y.ast p.1.2

/-- Whisker a 2-cell on the right factor of a composite. -/
def whiskerLeft (X : ParseCST S A) {Y Y' : ParseCST A B} (g : Y ⟶ Y') :
    comp X Y ⟶ comp X Y' :=
  ⟨fun p => ⟨(p.1.1, g.map p.1.2), p.2.trans (g.yield_map _).symm⟩, fun _ => rfl,
    fun p => g.ast_map p.1.2⟩

/-- Whisker a 2-cell on the left factor of a composite. -/
def whiskerRight {X X' : ParseCST S A} (f : X ⟶ X') (Y : ParseCST A B) :
    comp X Y ⟶ comp X' Y :=
  ⟨fun p => ⟨(f.map p.1.1, p.1.2), (f.ast_map _).trans p.2⟩, fun p => f.yield_map p.1.1,
    fun _ => rfl⟩

/-- Horizontal composition of 2-cells. -/
def hcomp {X X' : ParseCST S A} {Y Y' : ParseCST A B} (f : X ⟶ X') (g : Y ⟶ Y') :
    comp X Y ⟶ comp X' Y' :=
  whiskerRight f Y ≫ whiskerLeft X' g

/-- Reassociate nested fiber products of witnesses. -/
def associator (X : ParseCST S A) (Y : ParseCST A B) (Z : ParseCST B C) :
    comp (comp X Y) Z ≅ comp X (comp Y Z) where
  hom := ⟨fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩, fun _ => rfl,
    fun _ => rfl⟩
  inv := ⟨fun q => ⟨(⟨(q.1.1, q.1.2.1.1), q.2⟩, q.1.2.1.2), q.1.2.2⟩, fun _ => rfl,
    fun _ => rfl⟩

/-- The identity span is a left unit up to span isomorphism. -/
def leftUnitor (X : ParseCST S A) : comp (ParseCST.id S) X ≅ X where
  hom := ⟨fun p => p.1.2, fun p => p.2.symm, fun _ => rfl⟩
  inv := ⟨fun c => ⟨(X.yield c, c), rfl⟩, fun _ => rfl, fun _ => rfl⟩
  hom_inv_id := hom_ext (funext fun p => Subtype.ext (Prod.ext p.2.symm rfl))

/-- The identity span is a right unit up to span isomorphism. -/
def rightUnitor (X : ParseCST S A) : comp X (ParseCST.id A) ≅ X where
  hom := ⟨fun p => p.1.1, fun _ => rfl, fun p => p.2⟩
  inv := ⟨fun c => ⟨(c, X.ast c), rfl⟩, fun _ => rfl, fun _ => rfl⟩
  hom_inv_id := hom_ext (funext fun p => Subtype.ext (Prod.ext rfl p.2))

/-- Composition of span isomorphisms on both factors. -/
def compIso {X X' : ParseCST S A} {Y Y' : ParseCST A B} (e : X ≅ X') (e' : Y ≅ Y') :
    comp X Y ≅ comp X' Y' where
  hom := hcomp e.hom e'.hom
  inv := hcomp e.inv e'.inv
  hom_inv_id := hom_ext (funext fun p => Subtype.ext (Prod.ext
    (congrFun (congrArg Hom.map e.hom_inv_id) p.1.1) (congrFun (congrArg Hom.map e'.hom_inv_id) p.1.2)))
  inv_hom_id := hom_ext (funext fun p => Subtype.ext (Prod.ext
    (congrFun (congrArg Hom.map e.inv_hom_id) p.1.1) (congrFun (congrArg Hom.map e'.inv_hom_id) p.1.2)))

/-! ## Erasure to relations and canonical spans -/

/-- Erase witnesses: `s` parses to `a` when some tree yields `s` and denotes `a`. -/
def support (X : ParseCST S A) : S → A → Prop := fun s a => ∃ c, X.yield c = s ∧ X.ast c = a

/-- The canonical span of a relation: its trees are the related pairs. -/
def ofRel (R : S → A → Prop) : ParseCST S A where
  Cst := {p : S × A // R p.1 p.2}
  yield p := p.1.1
  ast p := p.1.2

/-- Span morphisms erase to inclusions of supports. -/
theorem support_mono {X Y : ParseCST S A} (f : X ⟶ Y) : support X ≤ support Y :=
  fun _ _ ⟨c, hy, ha⟩ => ⟨f.map c, (f.yield_map c).trans hy, (f.ast_map c).trans ha⟩

/-- Isomorphic spans have the same support. -/
theorem support_eq_of_iso {X Y : ParseCST S A} (e : X ≅ Y) : support X = support Y :=
  le_antisymm (support_mono e.hom) (support_mono e.inv)

/-- A map into a canonical span from any span whose support is contained in the relation. -/
def ofRelLift (X : ParseCST S A) {R : S → A → Prop} (h : support X ≤ R) : X ⟶ ofRel R :=
  ⟨fun c => ⟨(X.yield c, X.ast c), h _ _ ⟨c, rfl, rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩

/-- The unit of erasure: every span maps to the canonical span of its support. -/
def toOfRel (X : ParseCST S A) : X ⟶ ofRel (support X) := ofRelLift X le_rfl

/-- Canonical spans are functorial in inclusions of relations over fixed endpoints. -/
def ofRelMap {R R' : S → A → Prop} (h : R ≤ R') : ofRel R ⟶ ofRel R' :=
  ⟨fun p => ⟨p.1, h _ _ p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Canonical pairs are functorial in both endpoint functions: a pair related by `R`
goes to a pair related by `R'` when `R` is contained in the pullback of `R'`. -/
def ofRelMapEnds {S' A' : Type u} (σ : S → S') (f : A → A') {R : S → A → Prop}
    {R' : S' → A' → Prop} (h : ∀ s a, R s a → R' (σ s) (f a)) :
    (ofRel R).Cst → (ofRel R').Cst :=
  fun p => ⟨(σ p.1.1, f p.1.2), h _ _ p.2⟩

end ParseCST

/-! ## The span bicategory and its classifying category -/

/-- Endpoint types as the objects of the bicategory of witness-carrying parsers. -/
structure SpanObj : Type (u + 1) where
  /-- Build an endpoint object from a type. -/
  of ::
  /-- The underlying endpoint type. -/
  carrier : Type u

/-- Witness-carrying parsers form a bicategory: objects are endpoint types,
1-cells are spans `ParseCST S A` composed by fiber product, and 2-cells are span
morphisms.  Associativity and unit laws hold only up to the natural span
isomorphisms `associator`, `leftUnitor` and `rightUnitor`, so this is not a
strict bicategory. -/
instance SpanObj.bicategory : Bicategory SpanObj.{u} where
  Hom X Y := ParseCST X.carrier Y.carrier
  id X := ParseCST.id X.carrier
  comp X Y := ParseCST.comp X Y
  homCategory _ _ := ParseCST.category
  whiskerLeft X _ _ g := ParseCST.whiskerLeft X g
  whiskerRight f Y := ParseCST.whiskerRight f Y
  associator := ParseCST.associator
  leftUnitor := ParseCST.leftUnitor
  rightUnitor := ParseCST.rightUnitor
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := ParseCST.hom_ext (funext fun p =>
    Subtype.ext (Prod.ext (p.2.trans (η.yield_map p.1.2).symm) rfl))
  comp_whiskerLeft := by intros; exact ParseCST.hom_ext (funext fun _ => rfl)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := ParseCST.hom_ext (funext fun p =>
    Subtype.ext (Prod.ext rfl (p.2.symm.trans (η.ast_map p.1.1).symm)))
  whiskerRight_comp _ _ _ := ParseCST.hom_ext (funext fun _ => rfl)
  whisker_assoc := by intros; exact ParseCST.hom_ext (funext fun _ => rfl)
  whisker_exchange _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

namespace ParseCST

variable {S A : Type u}

/-- Spans are related when they are isomorphic over the fixed endpoints. -/
def isoSetoid (S A : Type u) : Setoid (ParseCST S A) where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X => ⟨Iso.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

/-- Isomorphism classes of spans over fixed endpoints. -/
abbrev IsoClass (S A : Type u) : Type (u + 1) := Quotient (isoSetoid S A)

/-- Erase an isomorphism class of spans to the common support of its members. -/
def IsoClass.support : IsoClass S A → S → A → Prop :=
  Quotient.lift ParseCST.support fun _ _ ⟨e⟩ => support_eq_of_iso e

end ParseCST

/-- Endpoint types as the objects of the ordinary category of span isomorphism classes. -/
structure SpanClass : Type (u + 1) where
  /-- Build an endpoint object from a type. -/
  of ::
  /-- The underlying endpoint type. -/
  carrier : Type u

/-- The classifying category of the span bicategory: homs are isomorphism classes of
witness-carrying parsers.  Witness multiplicities survive: isomorphic spans have
equivalent tree types over each pair of endpoints. -/
instance SpanClass.category : Category SpanClass.{u} where
  Hom X Y := ParseCST.IsoClass X.carrier Y.carrier
  id X := ⟦ParseCST.id X.carrier⟧
  comp f g := Quotient.map₂ ParseCST.comp
    (fun _ _ (h : Nonempty (_ ≅ _)) _ _ (h' : Nonempty (_ ≅ _)) =>
      h.elim fun e => h'.elim fun e' => ⟨ParseCST.compIso e e'⟩) f g
  id_comp f := Quotient.inductionOn f fun X => Quotient.sound ⟨ParseCST.leftUnitor X⟩
  comp_id f := Quotient.inductionOn f fun X => Quotient.sound ⟨ParseCST.rightUnitor X⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun X Y Z =>
    Quotient.sound ⟨ParseCST.associator X Y Z⟩

end Silmaril.Formats.Parser
