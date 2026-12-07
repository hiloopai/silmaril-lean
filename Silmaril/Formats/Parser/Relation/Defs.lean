module

public import Silmaril.Formats.Parser.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.CompleteLattice

@[expose] public section

/-!
# Relational parsers over an arbitrary carrier

`ParseAST S A` is a relation `S → A → Prop`: `R s a` says that the complete
carrier value `s` has `a` as one of its parses.  The carrier `S` is arbitrary.
`BytesParse`, `StringParse` and `NatParse` are the specializations to byte
lists, strings and natural numbers; `BytesParse A` is definitionally the
existing `Silmaril.Formats.Parser.ParseRel A` (`parseRel_eq_bytesParse`), and
the existing `map`, `Sound`, `Complete`, `Exact` and `relMap` are the
specializations of the generic ones here (`Silmaril.Formats.Parser.Relation.Thms`).

## Fixed level

For fixed `S` and `A`, `ParseAST S A` carries Mathlib's pointwise
`CompleteBooleanAlgebra` on `S → A → Prop` (hence its `CompleteLattice`):
`R ≤ T` is inclusion, `⊔`/`sSup` are unions, `⊓`/`sInf` intersections, `⊥` the
parser that rejects everything and `⊤` the parser that admits every pair.
The posetal category of this order is `Silmaril.Formats.Parser.FixedAST`
(`Silmaril.Formats.Parser.Lattice.Defs`).

## AST reindexing (covariant in a function `f : A → B`)

* `map f R` is the existential direct image, `comap f T` the preimage and
  `forallMap f R` the universal image.  `map f ⊣ comap f ⊣ forallMap f` as
  Galois connections (`gc_map_comap`, `gc_comap_forallMap`).
* `Sound R T f` (every parse of `R` is carried by `f` to a parse of `T`) is
  `map f R ≤ T`, equivalently `R ≤ comap f T`.

## Carrier reindexing (contravariant in a carrier parser `P : ParseAST S' S`)

A carrier arrow from `S'` to `S` is a relation `P : ParseAST S' S`, read as a
parser from `S'`-values to `S`-values (for example a text decoder from bytes to
strings).  `pull P R : ParseAST S' A` admits `a` at `s'` when some `S`-parse
`s` of `s'` has `R`-parse `a`; it is the relational composite `comp P R`.

* Direction and composition: `comp P Q` is diagrammatic, first `P : S'' → S'`
  then `Q : S' → S`.  `pull (comp P Q) R = pull P (pull Q R)` and
  `pull ident R = R`, so `pull` is a strict contravariant functor from carriers
  with relational arrows to complete lattices with monotone maps.
* Lattice effects: `pull P ⊣ pullForall P`, so `pull P` preserves every join
  (`sSup`, `⊔`, `⊥`).  It does not preserve meets or `⊤` in general: a carrier
  value with two `S`-parses can satisfy two disjoint formats through different
  parses (`Silmaril.Formats.Parser.ParseAST.pull_inf_counterexample`).
  When `P` is `Functional` (a partial function, such as a strict decoder),
  binary and nonempty meets are preserved; `⊤` pulls back to the domain of `P`.
* Functional case: for a function `g : S' → S`, `pull (graph g) = precomp g`,
  which is a `CompleteLatticeHom` (`precompHom`): all joins and meets.

The two reindexings commute (`map_pull`, `comap_pull`), which is the explicit
connection between them used by the functional-square category in
`Silmaril.Formats.Parser.Category.Defs`.
-/

namespace Silmaril.Formats.Parser

open Silmaril.Formats.Tokenization

universe u u' u'' v v' v''

/-- A relational parser from carrier values `S` to abstract syntax `A`. -/
abbrev ParseAST (S : Type u) (A : Type v) : Type (max u v) := S → A → Prop

/-- Relational parsers from byte lists.  Definitionally `ParseRel A`. -/
abbrev BytesParse (A : Type v) : Type v := ParseAST Bytes A

/-- Relational parsers from strings (sequences of Unicode scalar values). -/
abbrev StringParse (A : Type v) : Type v := ParseAST String A

/-- Relational parsers from natural numbers. -/
abbrev NatParse (A : Type v) : Type v := ParseAST Nat A

namespace ParseAST

variable {S : Type u} {S' : Type u'} {S'' : Type u''} {A : Type v} {B : Type v'} {C : Type v''}

/-! ## Parse sets and basic predicates -/

/-- The ASTs admitted at one carrier value. -/
def parses (R : ParseAST S A) (s : S) : Set A := {a | R s a}

/-- A carrier value has at least one parse. -/
def accepts (R : ParseAST S A) (s : S) : Prop := ∃ a, R s a

/-- At most one parse per carrier value. -/
def Functional (R : ParseAST S A) : Prop := ∀ ⦃s a a'⦄, R s a → R s a' → a = a'

/-- At least one parse per carrier value. -/
def Total (R : ParseAST S A) : Prop := ∀ s, accepts R s

/-- The graph of a total function. -/
def graph (f : S → A) : ParseAST S A := fun s a => f s = a

/-- The graph of a partial function. -/
def ofPartial (f : S → Option A) : ParseAST S A := fun s a => f s = some a

/-- The identity carrier parser: each value parses to itself. -/
def ident : ParseAST S S := fun s t => s = t

/-- Diagrammatic relational composition: first `P`, then `Q`. -/
def comp (P : ParseAST S'' S') (Q : ParseAST S' S) : ParseAST S'' S :=
  fun x z => ∃ y, P x y ∧ Q y z

/-! ## AST reindexing -/

/-- Existential direct image along an AST map. -/
def map (f : A → B) (R : ParseAST S A) : ParseAST S B := fun s b => ∃ a, R s a ∧ f a = b

/-- Preimage along an AST map. -/
def comap (f : A → B) (T : ParseAST S B) : ParseAST S A := fun s a => T s (f a)

/-- Universal image along an AST map: every `f`-preimage of `b` is a parse. -/
def forallMap (f : A → B) (R : ParseAST S A) : ParseAST S B :=
  fun s b => ∀ a, f a = b → R s a

/-- Every parse of `R` is carried by `f` to a parse of `T`, at the same carrier value. -/
def Sound (R : ParseAST S A) (T : ParseAST S B) (f : A → B) : Prop :=
  ∀ ⦃s a⦄, R s a → T s (f a)

/-- Every parse of `T` is the `f`-image of a parse of `R`. -/
def Complete (R : ParseAST S A) (T : ParseAST S B) (f : A → B) : Prop :=
  ∀ ⦃s b⦄, T s b → ∃ a, R s a ∧ f a = b

/-- `T` is exactly the direct image of `R` along `f`. -/
def Exact (R : ParseAST S A) (T : ParseAST S B) (f : A → B) : Prop :=
  ∀ s b, T s b ↔ ∃ a, R s a ∧ f a = b

/-! ## Carrier reindexing -/

/-- Pull a parser over `S` back along a carrier parser `P` from `S'` to `S`. -/
def pull (P : ParseAST S' S) (R : ParseAST S A) : ParseAST S' A := comp P R

/-- Right adjoint of `pull P`: `a` is admitted at `s` when every `S'`-value that
parses to `s` has `a` as an `R'`-parse. -/
def pullForall (P : ParseAST S' S) (R' : ParseAST S' A) : ParseAST S A :=
  fun s a => ∀ s', P s' s → R' s' a

/-- Precomposition with a carrier function: the functional case of `pull`. -/
def precomp (g : S' → S) (R : ParseAST S A) : ParseAST S' A := fun s' a => R (g s') a

end ParseAST

end Silmaril.Formats.Parser
