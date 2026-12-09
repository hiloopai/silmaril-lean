module

public import Silmaril.Formats.Parser.Relation.Thms
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.Order.Category.PartOrd
public import Mathlib.CategoryTheory.Opposites

@[expose] public section

/-!
# The fixed-carrier, fixed-AST parser lattice as a posetal category

`FixedAST S A` is `ParseAST S A` under a separate name, so that it can carry
Mathlib's preorder category (`CategoryTheory.Preorder.smallCategory`) without
putting a category instance on the function type `S → A → Prop` (which already
has Mathlib's pointwise `Pi` category).  It carries the pointwise
`CompleteBooleanAlgebra`, so:

* there is a morphism `R ⟶ T` exactly when `R ≤ T`, and any two parallel
  morphisms are equal (the category is thin, `Quiver.IsThin`);
* by Mathlib's `CategoryTheory.Limits.CompleteLattice`, binary products are
  meets, binary coproducts are joins, limits are `iInf` and colimits `iSup`
  (`Silmaril.Formats.Parser.FixedAST.prod_eq_inf` and neighbours);
* the AST reindexings `map f ⊣ comap f ⊣ forallMap f` and the carrier
  reindexing `pull P ⊣ pullForall P` are adjunctions of functors between these
  categories (`mapComapAdj`, `comapForallMapAdj`, `pullAdj`).

These are statements about the fixed levels only.  Products and coproducts in
the categories with varying AST or carrier (`Silmaril.Formats.Parser.Category`)
are not meets and joins, and are not claimed.

## Functoriality in the indices

* `FixedAST.astReindex S : Type v ⥤ PartOrd` sends `A` to `FixedAST S A` and an AST
  function to its direct image `map`.
* `RelCarrier` is the category of types with carrier parsers as arrows
  (`X ⟶ Y` is `ParseAST X Y`, identity `ident`, diagrammatic composition
  `comp`).  `FixedAST.carrierReindex A : RelCarrierᵒᵖ ⥤ PartOrd` sends `S` to
  `FixedAST S A` and a carrier parser `P` to `pull P`.  The order maps are
  monotone and join-preserving; they are not lattice homomorphisms in general.
* `graphFunctor : Type u ⥤ RelCarrier` embeds functions as their graphs; along
  it, `pull` is precomposition.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u u' v v'

/-- Parsers from a fixed carrier to a fixed AST, ordered by inclusion, as a posetal category. -/
def FixedAST (S : Type u) (A : Type v) : Type (max u v) := ParseAST S A

namespace FixedAST

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

/-- View a relation as an object of the fixed level. -/
def of (R : ParseAST S A) : FixedAST S A := R

/-- The relation of an object of the fixed level. -/
def rel (X : FixedAST S A) : ParseAST S A := X

instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (FixedAST S A) :=
  inferInstanceAs (CompleteBooleanAlgebra (S → A → Prop))

/-- The posetal category of the fixed level: Mathlib's preorder category. -/
instance instCategory : SmallCategory (FixedAST S A) := Preorder.smallCategory _

/-- Direct image as a function between fixed levels. -/
def map (f : A → B) (X : FixedAST S A) : FixedAST S B := ParseAST.map f X.rel

/-- Preimage as a function between fixed levels. -/
def comap (f : A → B) (X : FixedAST S B) : FixedAST S A := ParseAST.comap f X.rel

/-- Universal image as a function between fixed levels. -/
def forallMap (f : A → B) (X : FixedAST S A) : FixedAST S B := ParseAST.forallMap f X.rel

/-- Carrier pullback as a function between fixed levels. -/
def pull (P : ParseAST S' S) (X : FixedAST S A) : FixedAST S' A := ParseAST.pull P X.rel

/-- Right adjoint of `pull` as a function between fixed levels. -/
def pullForall (P : ParseAST S' S) (X : FixedAST S' A) : FixedAST S A :=
  ParseAST.pullForall P X.rel

end FixedAST

namespace FixedAST

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

theorem gc_map_comap (f : A → B) :
    GaloisConnection (map (S := S) f) (comap f) := ParseAST.gc_map_comap f

theorem gc_comap_forallMap (f : A → B) :
    GaloisConnection (comap (S := S) f) (forallMap f) := ParseAST.gc_comap_forallMap f

theorem gc_pull_pullForall (P : ParseAST S' S) :
    GaloisConnection (pull (A := A) P) (pullForall P) := ParseAST.gc_pull_pullForall P

/-- Direct image as a functor between fixed levels. -/
def mapFunctor (f : A → B) : FixedAST S A ⥤ FixedAST S B := (gc_map_comap f).monotone_l.functor

/-- Preimage as a functor between fixed levels. -/
def comapFunctor (f : A → B) : FixedAST S B ⥤ FixedAST S A :=
  (gc_map_comap f).monotone_u.functor

/-- Universal image as a functor between fixed levels. -/
def forallMapFunctor (f : A → B) : FixedAST S A ⥤ FixedAST S B :=
  (gc_comap_forallMap f).monotone_u.functor

/-- Carrier pullback as a functor between fixed levels. -/
def pullFunctor (P : ParseAST S' S) : FixedAST S A ⥤ FixedAST S' A :=
  (gc_pull_pullForall P).monotone_l.functor

/-- The right adjoint of carrier pullback as a functor between fixed levels. -/
def pullForallFunctor (P : ParseAST S' S) : FixedAST S' A ⥤ FixedAST S A :=
  (gc_pull_pullForall P).monotone_u.functor

/-- `map f ⊣ comap f` as an adjunction of posetal categories. -/
def mapComapAdj (f : A → B) : mapFunctor (S := S) f ⊣ comapFunctor f :=
  (gc_map_comap f).adjunction

/-- `comap f ⊣ forallMap f` as an adjunction of posetal categories. -/
def comapForallMapAdj (f : A → B) : comapFunctor (S := S) f ⊣ forallMapFunctor f :=
  (gc_comap_forallMap f).adjunction

/-- `pull P ⊣ pullForall P` as an adjunction of posetal categories. -/
def pullAdj (P : ParseAST S' S) : pullFunctor (A := A) P ⊣ pullForallFunctor P :=
  (gc_pull_pullForall P).adjunction

end FixedAST

/-! ## Carriers with relational arrows -/

/-- Carrier types, with carrier parsers as morphisms. -/
structure RelCarrier : Type (u + 1) where
  /-- The carrier type. -/
  carrier : Type u

namespace RelCarrier

/-- Carrier parsers compose diagrammatically: `P ≫ Q` is `ParseAST.comp P Q`. -/
instance instCategory : LargeCategory RelCarrier.{u} where
  Hom X Y := ParseAST X.carrier Y.carrier
  id _ := ParseAST.ident
  comp P Q := ParseAST.comp P Q
  id_comp P := ParseAST.ident_comp P
  comp_id P := ParseAST.comp_ident P
  assoc P Q T := ParseAST.comp_assoc P Q T

/-- Functions as carrier parsers, through their graphs. -/
def graphFunctor : Type u ⥤ RelCarrier.{u} where
  obj S := ⟨S⟩
  map g := ParseAST.graph g
  map_id S := by funext x y; exact congrArg (· = y) (types_id_apply S x)
  map_comp f g := by
    change ParseAST.graph _ = ParseAST.comp (ParseAST.graph _) (ParseAST.graph _)
    rw [ParseAST.graph_comp_graph]; rfl

end RelCarrier

/-! ## Functoriality of the fixed levels in their indices -/

/-- Fixed levels over `S`, covariant in the AST through direct image. -/
def FixedAST.astReindex (S : Type u) : Type v ⥤ PartOrd.{max u v} where
  obj A := PartOrd.of (FixedAST S A)
  map f := PartOrd.ofHom ⟨FixedAST.map f, (FixedAST.gc_map_comap f).monotone_l⟩
  map_id A := PartOrd.ext fun X => by
    change ParseAST.map _ X = X
    rw [show ((𝟙 A : A ⟶ A) : A → A) = id from types_id A]; exact ParseAST.map_id X
  map_comp f g := PartOrd.ext fun X => by
    change ParseAST.map _ X = ParseAST.map _ (ParseAST.map _ X)
    rw [types_comp]; exact ParseAST.map_comp _ _ X

/-- Fixed levels with AST `A`, contravariant in the carrier through `pull`. -/
def FixedAST.carrierReindex (A : Type v) : RelCarrier.{u}ᵒᵖ ⥤ PartOrd.{max u v} where
  obj X := PartOrd.of (FixedAST X.unop.carrier A)
  map P := PartOrd.ofHom ⟨FixedAST.pull P.unop, (FixedAST.gc_pull_pullForall P.unop).monotone_l⟩
  map_id _ := PartOrd.ext fun R => ParseAST.pull_ident R
  map_comp P Q := PartOrd.ext fun R => ParseAST.pull_comp Q.unop P.unop R

end Silmaril.Formats.Parser
