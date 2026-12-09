module

public import Silmaril.Formats.Parser.Erasure.Defs
public import Silmaril.Formats.Parser.Relation.Laws
public import Mathlib.Logic.Relation
public import Mathlib.Order.Hom.Basic

@[expose] public section

/-!
# Partial equivalence relations induced by parsers

A parser `R : ParseAST S A` induces relations on its **source carrier** `S`.  This
module names them; the laws are in `Silmaril.Formats.Parser.Per.Thms`.

## The generated PER (canonical, covariant)

* `ParseAST.SharesAST R s t`: some AST is a parse of both `s` and `t`.  This is
  the generator.  It is symmetric, and reflexive exactly on `domain R`, but for a
  **nondeterministic** parser it is not transitive: if `0` parses to `false`, `1`
  parses to `false` and to `true`, and `2` parses to `true`, then `0` and `1`
  share an AST and so do `1` and `2`, but `0` and `2` do not
  (`ParseAST.sharesAST_not_transitive`).  It is therefore *not* used as a PER.
* `ParseAST.per R` is `Relation.TransGen (SharesAST R)`: the least transitive
  (hence the least symmetric and transitive) relation containing `SharesAST R`.
  It relates `s` and `t` when a finite chain of carrier values, each sharing an
  AST with the next, joins them.  Laws:
  * it is a PER (`Std.Symm`, `IsTrans` instances; bundled as `ParseAST.perOf`);
  * `per R s s ↔ s ∈ domain R`: carrier values without a parse (invalid inputs)
    are related to nothing, not even themselves (`per_refl_iff`,
    `not_per_left_of_not_mem_domain`);
  * generator and leastness: `SharesAST R ≤ per R`, and `per R ≤ r` for every
    transitive `r ≥ SharesAST R` (`per_le_of_sharesAST_le`, `isLeast_perOf`),
    with an induction principle (`per_induction`);
  * on the valid carrier subtype `TaggedCar R = {s // s ∈ domain R}` it is the
    equivalence closure of `SharesAST` (`domainSetoid_eq_eqvGen`), so its classes
    are the connected components of the "shares an AST" graph on valid inputs;
  * for a functional parser (at most one AST per input) it equals `SharesAST R`
    (`per_eq_sharesAST_of_functional`), the usual kernel of a partial function:
    `per (ofPartial f) s t ↔ ∃ a, f s = some a ∧ f t = some a` and
    `per (graph g) s t ↔ g s = g t`.
  * it is monotone in `R` and is preserved by every sound parser square, with
    changing carrier (`per_map_of_square`) or fixed carrier (`per_le_of_sound`).

It is covariant: `ParseAST.perFunctor : ParseAST.Obj ⥤ PerObj` sends a square to
its carrier function, and `ParseAST.CarrierObj.perFunctor S` sends a sound AST
map at a fixed carrier to an inclusion of PERs on `S`.

## Equality of nonempty parse fibers (a different relation)

`ParseAST.sameParses R s t` says that `s` has a parse and `s` and `t` have exactly
the same set of parses.  It is also a PER with domain `domain R`, and for a
functional parser it equals `per R`.  It means something stronger: no result of
the parser distinguishes `s` from `t`.  For nondeterministic parsers it is in
general strictly smaller than `per R`, and it is **not** preserved by sound maps:
adding a parse to one input can separate two inputs
(`sameParses_not_preserved_by_sound`).  It is preserved by exact AST images
(`sameParses_map`) and reflected by precomposition (`sameParses_precomp_iff`).
There is accordingly no functor for it.

## Witness-carrying parsers

`ParseCST.per X` is `ParseAST.per (ParseCST.support X)`: the PER of the existential
erasure.  `ParseCST.SameAST X s t` (two trees, one yielding `s` and one yielding
`t`, with the same AST) is a direct generator: `ParseCST.per X` is its transitive
closure (`ParseCST.per_eq_transGen_sameAST`).  Witness multiplicities are
irrelevant to the PER.  On canonical spans `ParseCST.per (ofRel R) = ParseAST.per R`
(`ParseCST.per_ofRel`, a simp lemma).

## Bundled PERs

`CarrierPER S` is a symmetric, transitive relation on `S`, ordered by inclusion.
`PerObj` is the category of carriers with a PER and relation-preserving functions.
For `S : Type`, `CarrierPER.rel` is a `Silmaril.IsPartialEquivalence`, and
`ParseAST.per` agrees with `Silmaril.EncRel.per` (`ParseAST.per_eq_encRel_per`).
`Silmaril.Formats.Parser.Per.Category` relates `CarrierPER` to `Silmaril.Formats.PER`
and `PerObj` to the existing extensional category `Silmaril.Formats.PerCat`, and proves
`ParseAST.perFunctor` compatible with `Silmaril.Formats.relationsToPER`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u v

/-! ## Bundled PERs -/

/-- A partial equivalence relation on a carrier `S`: symmetric and transitive. -/
@[ext] structure CarrierPER (S : Type u) : Type u where
  /-- The underlying relation. -/
  rel : S → S → Prop
  symm : ∀ ⦃s t⦄, rel s t → rel t s
  trans : ∀ ⦃s t r⦄, rel s t → rel t r → rel s r

namespace CarrierPER

variable {S : Type u}

/-- PERs on a fixed carrier, ordered by inclusion of relations. -/
instance partialOrder : PartialOrder (CarrierPER S) :=
  PartialOrder.lift CarrierPER.rel fun _ _ => CarrierPER.ext

/-- The domain of a PER: the self-related values. -/
def Dom (P : CarrierPER S) : Set S := {s | P.rel s s}

end CarrierPER

/-- A carrier with a PER. -/
structure PerObj : Type (u + 1) where
  /-- The carrier type. -/
  S : Type u
  /-- The PER on it. -/
  per : CarrierPER S

/-- A carrier function that sends related values to related values. -/
@[ext] structure PerObj.Hom (X Y : PerObj.{u}) : Type u where
  /-- The carrier function. -/
  toFun : X.S → Y.S
  map_rel : ∀ ⦃s t⦄, X.per.rel s t → Y.per.rel (toFun s) (toFun t)

instance PerObj.instCategory : Category.{u} PerObj.{u} where
  Hom := PerObj.Hom
  id _ := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ _ h => g.map_rel (f.map_rel h)⟩

/-- Forget a carrier with a PER to its carrier. -/
def PerObj.forget : PerObj.{u} ⥤ Type u where
  obj X := X.S
  map f := TypeCat.ofHom f.toFun

/-- PERs on `S` as objects of `PerObj`; an inclusion goes to the identity function. -/
def CarrierPER.incl (S : Type u) : CarrierPER S ⥤ PerObj.{u} where
  obj P := ⟨S, P⟩
  map h := ⟨id, fun s t hst => leOfHom h s t hst⟩

namespace ParseAST

variable {S : Type u} {A : Type v}

/-! ## Relational parsers -/

/-- `s` and `t` have a common parse.  The generator of `per R`; not transitive for
nondeterministic parsers. -/
def SharesAST (R : ParseAST S A) (s t : S) : Prop := ∃ a, R s a ∧ R t a

/-- The PER generated by sharing an AST: the transitive closure of `SharesAST R`. -/
def per (R : ParseAST S A) : S → S → Prop := Relation.TransGen (SharesAST R)

/-- `s` has a parse, and `s` and `t` have exactly the same parses. -/
def sameParses (R : ParseAST S A) (s t : S) : Prop := s ∈ domain R ∧ parses R s = parses R t

instance (R : ParseAST S A) : Std.Symm (SharesAST R) where
  symm _ _ := fun ⟨a, hs, ht⟩ => ⟨a, ht, hs⟩

instance (R : ParseAST S A) : Std.Symm (per R) :=
  inferInstanceAs (Std.Symm (Relation.TransGen (SharesAST R)))

instance (R : ParseAST S A) : IsTrans S (per R) :=
  inferInstanceAs (IsTrans S (Relation.TransGen (SharesAST R)))

/-- The generated PER, bundled. -/
def perOf (R : ParseAST S A) : CarrierPER S :=
  ⟨per R, fun _ _ => Std.Symm.symm _ _, fun _ _ _ => IsTrans.trans _ _ _⟩

end ParseAST

/-! ## Witness-carrying parsers -/

namespace ParseCST

variable {S A : Type u}

/-- Two trees, one yielding `s` and one yielding `t`, denote the same AST. -/
def SameAST (X : ParseCST S A) (s t : S) : Prop :=
  ∃ c c', X.yield c = s ∧ X.yield c' = t ∧ X.ast c = X.ast c'

/-- The PER of a witness-carrying parser: the PER of its support. -/
def per (X : ParseCST S A) : S → S → Prop := ParseAST.per (support X)

/-- Equality of nonempty parse fibers of the support. -/
def sameParses (X : ParseCST S A) : S → S → Prop := ParseAST.sameParses (support X)

end ParseCST

end Silmaril.Formats.Parser
