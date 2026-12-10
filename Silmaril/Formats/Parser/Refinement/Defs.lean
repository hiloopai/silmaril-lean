module

public import Silmaril.Formats.Parser.CST.Thms
public import Silmaril.Formats.Parser.Category.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

@[expose] public section

/-!
# Support-bounded witness refinements

A `BoundedSpan R` is a witness-carrying parser whose support is contained in
`R`.  `ExactSpan R` keeps the same endpoint types and requires equality with
`R`.  The canonical span `ParseCST.ofRel R` is terminal among bounded spans.

The decoration structures below keep the distinction between an AST paired
with data and the literal disjoint sum of two types.  A dependent decoration
uses `Sigma`, so its type may vary with the AST.

The XML profile that instantiates these definitions is documented against XML
1.0 Fifth Edition §2.11 and Namespaces in XML 1.0 Third Edition in
`docs/projects/formats/xml-svg.md`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory
open CategoryTheory.Limits

universe u v

variable {S A : Type u}

/-- A witness span with support bounded by a fixed relation. -/
structure BoundedSpan (R : S → A → Prop) where
  span : ParseCST S A
  bounded : ParseCST.support span ≤ R

namespace BoundedSpan

instance category (R : S → A → Prop) : Category (BoundedSpan R) where
  Hom X Y := X.span ⟶ Y.span
  id X := 𝟙 X.span
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The canonical satisfying-pair span for the bound relation. -/
def canonical (R : S → A → Prop) : BoundedSpan R :=
  ⟨ParseCST.ofRel R, by simp [ParseCST.support_ofRel]⟩

/-- Every bounded span has its canonical support map. -/
def toCanonical {R : S → A → Prop} (X : BoundedSpan R) :
    X ⟶ canonical R := by
  change X.span ⟶ ParseCST.ofRel R
  exact ParseCST.ofRelLift X.span X.bounded

/-- Maps into the canonical family are unique because canonical trees are pairs. -/
theorem toCanonical_unique {R : S → A → Prop} (X : BoundedSpan R)
    (f g : X ⟶ canonical R) : f = g := by
  exact ParseCST.hom_ofRel_ext _ _

/-- The canonical satisfying-pair family is terminal in the bounded category. -/
def canonicalTerminal (R : S → A → Prop) : IsTerminal (canonical R) :=
  IsTerminal.ofUniqueHom (fun X => toCanonical X) (fun X f => toCanonical_unique X f (toCanonical X))

end BoundedSpan

/-- A witness span whose support is exactly a fixed relation. -/
structure ExactSpan (R : S → A → Prop) where
  span : ParseCST S A
  exact : ParseCST.support span = R

namespace ExactSpan

instance category (R : S → A → Prop) : Category (ExactSpan R) where
  Hom X Y := X.span ⟶ Y.span
  id X := 𝟙 X.span
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The canonical pair span is exact for its defining relation. -/
def canonical (R : S → A → Prop) : ExactSpan R :=
  ⟨ParseCST.ofRel R, ParseCST.support_ofRel R⟩

/-- An exact span forgets to a bounded span. -/
def toBounded (R : S → A → Prop) : ExactSpan R ⥤ BoundedSpan R where
  obj X := ⟨X.span, by simp [X.exact]⟩
  map f := f

end ExactSpan

/-- A restriction predicate on concrete witnesses. -/
def Restriction (X : ParseCST S A) (keep : X.Cst → Prop) : ParseCST S A where
  Cst := {c // keep c}
  yield c := X.yield c.1
  ast c := X.ast c.1

/-- The support of a restriction is contained in the original support. -/
theorem support_restriction_le (X : ParseCST S A) (keep : X.Cst → Prop) :
    ParseCST.support (Restriction X keep) ≤ ParseCST.support X := by
  intro s a h
  rcases h with ⟨c, rfl, rfl⟩
  exact ⟨c.1, rfl, rfl⟩

/-- A restriction is support-complete exactly when every original pair remains witnessed. -/
def RestrictionComplete (X : ParseCST S A) (keep : X.Cst → Prop) : Prop :=
  ∀ ⦃s a⦄, ParseCST.support X s a → ∃ c : X.Cst, keep c ∧ X.yield c = s ∧ X.ast c = a

theorem support_restriction_eq (X : ParseCST S A) (keep : X.Cst → Prop)
    (h : RestrictionComplete X keep) :
    ParseCST.support (Restriction X keep) = ParseCST.support X := by
  apply le_antisymm (support_restriction_le X keep)
  intro s a hX
  rcases h hX with ⟨c, hc, hy, ha⟩
  exact ⟨⟨c, hc⟩, hy, ha⟩

/-- A canonical relation subfamily has a unique pair map when its support is bounded. -/
def canonicalSubfamily {R T : S → A → Prop} (h : T ≤ R) :
    ParseCST.ofRel T ⟶ ParseCST.ofRel R := ParseCST.ofRelMap h

theorem canonicalSubfamily_unique {R T : S → A → Prop} (_h : T ≤ R)
    (f g : ParseCST.ofRel T ⟶ ParseCST.ofRel R) : f = g := by
  exact ParseCST.hom_ofRel_ext _ _

/-! ## CST to AST with decoration -/

/-- A decoration whose type may depend on the AST. -/
structure ASTDecoration (A : Type u) where
  D : A → Type v

/-- A witness together with its dependent decoration. -/
structure DecoratedCST (X : ParseCST S A) (dec : ASTDecoration A) where
  cst : X.Cst
  decoration : dec.D (X.ast cst)

/-- The dependent sum of AST and decoration. -/
def DecoratedCST.sigma {X : ParseCST S A} {dec : ASTDecoration A} :
    DecoratedCST X dec → Sigma dec.D
  | x => ⟨X.ast x.cst, x.decoration⟩

/-- The AST projection of the dependent sum agrees with the CST AST map. -/
theorem DecoratedCST.sigma_fst {X : ParseCST S A} {dec : ASTDecoration A}
    (x : DecoratedCST X dec) : (x.sigma).1 = X.ast x.cst := rfl

/-- A literal paired decoration for a constant type `D`. -/
def pairedDecoration (A D : Type u) := A × D

/-- The literal disjoint sum remains available when the intended data is a sum. -/
def sumDecoration (A D : Type u) := A ⊕ D

/-- Realization of decorated witnesses into a carrier. -/
structure DecorationRealization (X : ParseCST S A) (dec : ASTDecoration A) where
  realize : DecoratedCST X dec → S
  commutes : ∀ x, realize x = X.yield x.cst

/-- A realization after forgetting witnesses and retaining AST plus decoration. -/
structure SigmaRealization (X : ParseCST S A) (dec : ASTDecoration A) where
  realize : Sigma dec.D → S
  commutes : ∀ x, realize (DecoratedCST.sigma x) = X.yield x.cst

/-- The realization factors through `AST × D` when it is constant on decoration fibers. -/
def FiberConstant {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) : Prop :=
  ∀ ⦃x y : DecoratedCST X dec⦄, DecoratedCST.sigma x = DecoratedCST.sigma y → r x = r y

/-- A realization factors through the dependent AST-decoration sum. -/
def FactorsThroughSigma {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) : Prop :=
  ∃ q : Sigma dec.D → S, ∀ x, q (DecoratedCST.sigma x) = r x

/-- A fiber-constant realization descends to the dependent sum. -/
noncomputable def descend {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) (_h : FiberConstant r) :
    (covered : ∀ z : Sigma dec.D, ∃ x : DecoratedCST X dec, DecoratedCST.sigma x = z) →
      Sigma dec.D → S :=
  fun covered z => r (Classical.choose (covered z))

theorem descend_eq {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) (h : FiberConstant r)
    (covered : ∀ z : Sigma dec.D, ∃ x : DecoratedCST X dec,
      DecoratedCST.sigma x = z) (x : DecoratedCST X dec) :
    descend r h covered (DecoratedCST.sigma x) = r x := by
  apply h
  exact (Classical.choose_spec (covered (DecoratedCST.sigma x))).trans rfl

theorem descend_commutes {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) (h : FiberConstant r)
    (covered : ∀ z : Sigma dec.D, ∃ x : DecoratedCST X dec,
      DecoratedCST.sigma x = z)
    (commutes : ∀ x, r x = X.yield x.cst) :
    ∀ x, descend r h covered (DecoratedCST.sigma x) = X.yield x.cst := by
  intro x
  rw [descend_eq r h covered x]
  exact commutes x

theorem factorsThroughSigma_iff_of_covered {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S)
    (covered : ∀ z : Sigma dec.D, ∃ x : DecoratedCST X dec,
      DecoratedCST.sigma x = z) :
    FactorsThroughSigma r ↔ FiberConstant r := by
  constructor
  · rintro ⟨q, hq⟩ x y hxy
    rw [← hq x, ← hq y, hxy]
  · intro h
    refine ⟨descend r h covered, ?_⟩
    intro x
    exact descend_eq r h covered x

/-- Commuting projection/realization condition for an AST-decoration map. -/
def CommutesWithAST {X : ParseCST S A} {dec : ASTDecoration A}
    (r : DecoratedCST X dec → S) : Prop :=
  ∀ x, r x = X.yield x.cst

end Silmaril.Formats.Parser
