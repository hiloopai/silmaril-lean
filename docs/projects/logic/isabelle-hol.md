# Isabelle/HOL object logic and Lem library primitives

The [native theory](../../../Silmaril/Logic/Isabelle/HOL/Native/Defs.lean)
interprets Isabelle object operations in the shared HOL term language.
The [Boolean compiler](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Inline.lean)
uses these terms to eliminate resolved Lem primitives. Its output can
be proved in the initial HOL signature, which has no user constants.

## A parsed Boolean proof

```lem
open import Bool
let by_eq (p : bool) (q : bool) = imp (equiv p q) (imp p q)
assert equality_use : by_eq true (not false)
```

[The Lean example](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Example.lean)
compiles the open function body. The two innermost variables become
free HOL names 0 for `q` and 1 for `p`. The canonical keys are
`["Bool", "<->"]` and `["Bool", "-->"]`. The resulting judgment is
`Trueprop ((p = q) ⟶ (p ⟶ q))`.

1. Assume `Trueprop (p = q)` and `Trueprop p` locally.
2. Use `eq_reflection` to obtain Pure equality `p ≡ q`. Substitute
   in the context `Trueprop □` to get `Trueprop q`.
3. Discharge both assumptions by Pure and object implication introduction.

[The proof tree](../../../Silmaril/Logic/Isabelle/HOL/Native/Derivation.lean)
works already in the four-rule presentation. There are no global premises.
`by_eq` transfers the result for all Boolean arguments. The example uses
`True` and `¬False`, so both premises hold. `inequivalent` rules out a
premise-free proof of the compiled comparison of true with false.

[`Example.verified`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Parsed.lean)
checks parsing and linking of the displayed client in the canonical Bool
scope using [`lem_files%` and `lem_claim%`](../../../Silmaril/Logic/Lem/Shallow/Notation.lean).
It identifies the actual typed definition, assertion, and their
qualified keys. The assertion holds in the designated runtime, at every
abstract type interpretation, and under the general Isabelle translation.
`verified_import` specializes this result to the exports of **any**
successful `Library.Boolean.Import .isabelle empty ops ds`. The Lean
theorem contains the client text. Loading the complete upstream library
file is a separate executable check.

## Write a checked object judgment

The [Isabelle quotation interface](isabelle-quotations.md) accepts typed
binders and named variables. For example,
`isa%[S; p :: bool := 1, q :: bool := 0 | Trueprop (p = q ⟶ p ⟶ q)]`
builds the same certificate as `transport` below. The individual
constructors remain useful when composing existing certificates.

```lean
module
import Silmaril.Logic.Isabelle.HOL.Native.Derivation

open Silmaril.Logic
open scoped Silmaril.Logic.Isabelle.HOL.Native Silmaril.Logic.Isabelle.HOL.Shallow

noncomputable def transport (S : Institution.Metatheory.HolSig) :=
  let wf : HOLLight.Ty.bool.WellFormed S.sig.tyOps := trivial
  let p := HOLLight.Shallow.Quote.fvar.{0} (sig := S.sig) (Γ := []) 1 wf
  let q := HOLLight.Shallow.Quote.fvar.{0} (sig := S.sig) (Γ := []) 0 wf
  isa_prop% ((p =ᵢ q) ⟶ᵢ (p ⟶ᵢ q))

example (S : Institution.Metatheory.HolSig) :
    Isabelle.Derivation.Proof (Isabelle.HOL.Native.theory.obj S) ∅ [] [] (transport S).formula :=
  Isabelle.HOL.Native.transport Isabelle.HOL.Native.includes (S := S)
    (HOLLight.HasType.fvar 1 (A := .bool) trivial) (HOLLight.HasType.fvar 0 (A := .bool) trivial)
```

The scoped `⟶ᵢ` builds a HOL Boolean. `⟹ᵢ` builds a Pure implication.
`isa_forall%` and `isa_exists%` bind the nearest object index in a
Boolean quotation. `isa_all%` binds an index in a Pure quotation.
`Native.atomize_all` proves the pointwise correspondence under Trueprop.
[An example with two binders](../../../Silmaril/Logic/Isabelle/HOL/Native/Examples.lean)
proves validity of `∀p. ∃q. q = (if p then False else True) ∧ q = (¬p)`
in every standard model. `Native.sound` interprets a Pure derivation of
a quotation when its global premises are valid and its local hypotheses
hold at the valuation of the conclusion.

## What the theory presents

[HOL.thy][hol] declares Trueprop, implication, equality and definite
description. Equality here is actual carrier equality. Implication uses
the shared equality-based encoding and satisfies `impI` and `mp`.
After this interpretation, use the shared terms for True, All, Ex,
False, Not and disjunction. `⟷` abbreviates equality at type bool.

* `andTerm` expands Isabelle's `∀R. (P ⟶ Q ⟶ R) ⟶ R`.
  `conj_eq` proves agreement with HOL Light's distinct conjunction term.
  `andQuote` therefore exposes the shared Boolean semantics.
* `ifTerm` uses the predicate
  `(P = True ⟶ z = x) ∧ (P = False ⟶ z = y)`.
  `branches_iff` characterizes its unique solution. By
  `description_if`, **any** interpretation of `The` satisfying
  `the_eq_trivial` must return that solution. The term uses shared
  Hilbert selection. No equality between `THE` and `SOME` on
  non-unique predicates is needed.

`Native.theory` joins the [four schemas](isabelle-institutions.md) with
Pure universal closures of eta-expanded `ext`, `the_eq_trivial`,
`True_or_False` and [`someI` from Hilbert_Choice.thy][choice].
Each has a [typed quotation](../../../Silmaril/Logic/Isabelle/HOL/Native/Rules.lean).
`selection` specializes the choice rule twice and derives the object
implication. `subst` derives substitution by reflection for typed,
locally closed operands in a judgment context with one hole.

[`models_iff`, `inclusion_isIso` and `entails_iff`](../../../Silmaril/Logic/Isabelle/HOL/Native/Thms.lean)
use the existing Pure axiom functor. In arbitrary model universes the
inclusion preserves the model class, induces an institutional
isomorphism and leaves semantic consequence unchanged for the same
premises. This uses nonempty carriers, two-valued Booleans, full
function spaces and classical selection. It gives no proof of
deductive conservativity or completeness.

## Primitive and operand obligations

| Entry point | What is checked |
| --- | --- |
| [`primitive_eval`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Primitives.lean) | The whole curried function of a resolved Bool reference agrees under the shared structural carrier encoding. No target slot equation is required. |
| [`installed_eval`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Adapter.lean) | For the general library linker, use the actual key and scheme, designated carriers, and the symbol realization supplied by [`Library.Adapter.installed`](../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean). The same curried term denotes the encoded runtime reference. |
| [`inline?`, `Inlined.eval_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Thms.lean) | The executable pass accepts Boolean literals, Boolean locals, saturated applications of the six Bool symbols and the Boolean instance of the data conditional. Erasure identifies the original source term. Corresponding locals give equal values, including false. |
| `Inlined.valid_iff`, `compare`, `extended_iff`, `runtime_iff` | Both directions hold for validity, the generic linked compiler, and transport through checked world extensions. The runtime comparison uses the original designated carriers. |
| `Inlined.transfer` | A proof tree and validity of its additional global premises in one expanded model imply the source conclusion for every local assignment. |
| `conditional_eval` | For an arbitrary result type, supply an equivalence at this assignment and evaluations of the guard and two arms. |
| [`all_eval`, `every_eval`, `someWhere_eval`, `singleton_eval`](../../../Silmaril/Logic/Lem/ToIsabelle/Quantifiers.lean) | The [source operators](lem-sugar.md) use a linked full quantifier or Boolean enumeration. Unbounded quantification requires a carrier bijection and pointwise predicate agreement. Singleton membership lowers to actual equality on corresponding operands. |

[Bool's source checker][checker] verifies selected equations.
`Import.source`, `Import.resolves` and `Op.lookup` pin the definitions,
aliases and resolved symbols. `Equation.realizes` and `applied_iff`
characterize source and target results by the same truth table. The
[original library][bool] maps five operations to Isabelle syntax and
defines xor inline by negated equivalence. The [Eq bool instance][eq]
uses `equiv`. An arbitrary overloaded comparator still needs its own
equality law. No spelling or backend quotation proves that law.

The executable Boolean pass handles the monomorphic Bool world. It rejects
partial applications, other references and wrong instances. Curried
quotations and the quantifier laws are separate compositional APIs.
The [general compiler](lem-isabelle.md) still handles remaining primitives
through checked linkage. Ground equivalences can vary with nominal
arguments and type assignments.

## Equality and products

[Basic_classes][basic] selects structural equality for `(=)`, `pairEqual`
and the tuple equalities on Isabelle. Structural inequality negates this
equality. There are two distinct reasons to reject a direct use of other
externals.

| Source names | Pinned Isabelle backend |
| --- | --- |
| `defaultCompare`, `defaultLess`, `defaultLessEq`, `defaultGreater`, `defaultGreaterEq` | Explicitly undefined. These declarations do not denote Isabelle's `undefined` or specify an order. |
| `pairEqualBy` | Unavailable for Isabelle. Only the OCaml and Coq targets have replacements. |

[The equality bridge](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Equality.lean)
proves an exact criterion for replacing a *curried* comparator by HOL
equality. At the chosen type assignment, it must return true exactly on
equal inputs. `selected_iff` applies this test to the dictionary selected
by the [class compiler](lem-classes.md), assuming the standard data
operations. A method's spelling does not imply this law. For a lawful
comparator, `compare_iff` compares the original translation with the
equation compiled in a frame containing only the two operands' references.

Isabelle defines [`Pair_Rep a b`][product] by
`λx y. x = a ∧ y = b`. The [object quotations](../../../Silmaril/Logic/Isabelle/HOL/Native/Product/Defs.lean)
include that term, its range predicate and two choice-based projections.
The [product laws](../../../Silmaril/Logic/Isabelle/HOL/Native/Product/Thms.lean)
give a bijection with the shared HOL predicate carrier. Under that
bijection the constructor is `Abs_prod (Pair_Rep a b)`. Both projections
recover their input coordinate. This interprets the typedef semantically.
The projections agree with Isabelle's selectors on pairs.

[Pair construction and projection](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Product.lean)
commute with injective encodings of the components. Product equality can
therefore use equality at a function type. The constantly false predicate
lies outside the representing subset, so unrestricted quantification over
that function type would be unsound. The general compiler continues to
represent each fully instantiated product by a ground type operator.
`Product.all_iff` and `Product.ex_iff` justify restricting each quantifier
to the range using the quoted domain predicate.

[`pairByQuote`](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/PairBy.lean)
implements the [componentwise algorithm][pairby] explicitly. On represented
pairs it agrees with object equality for all inputs **if and only if**
both supplied comparators are equality. Necessity uses nonemptiness of
both factors. This construction does not enable an upstream Isabelle
replacement for `pairEqualBy`.

[The congruence proof](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Congruence.lean)
uses HOL type variables for the two components. Its one local premise
is `Trueprop (y = z)`. Apply `Native.argCong` to `Pair_Rep x` to
derive `Trueprop (Pair_Rep x y = Pair_Rep x z)`. Reflexivity, equality
reflection and Pure substitution suffice. `result_iff` identifies the
conclusion at each assignment with equality of the two pairs.

## Reproduce the checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic +Silmaril.Logic.Lem.ToIsabelle.Audits'
lake env leanchecker --fresh Silmaril.Logic.Lem.ToIsabelle.Audits
```

For external corroboration use Lem at [3802cb04][bool] and Isabelle2026.
Save the client above as `transport.lem` in an empty directory, set
`LEMLIB` to the absolute path of Lem's library, and run the following.

```sh
mkdir LEM
lem -isa -auxiliary_level all -outdir LEM "$LEMLIB/bool.lem"
lem -isa -auxiliary_level all transport.lem
cat > ROOT <<'ROOT'
session LEM in LEM = HOL +
  theories Lem_bool Lem_boolAuxiliary
session TransportCheck = HOL +
  sessions LEM
  theories TransportAuxiliary Check
ROOT
cat > Check.thy <<'THY'
theory Check imports Transport begin
lemma transport_all: "by_eq p q"
  unfolding by_eq_def by (intro impI, erule subst, assumption)
lemma transport_premises: "(True = (\<not> False)) \<and> True" by simp
lemma conditional_choice: "(SOME z. (b = True \<longrightarrow> z = x) \<and> (b = False \<longrightarrow> z = y)) = (if b then x else y)"
  by (cases b) simp_all
end
THY
isabelle build -D . -o quick_and_dirty=false -o skip_proofs=false
```

Isabelle checked the unedited generated theories, including the 22 Bool
assertions and the client assertion. The [backend][backend] emits an
auxiliary proof attempt for each assertion. The Lean proof uses explicit
rules and does not trust that tactic, Lem's printer or Isabelle's kernel.
The source checker records five term replacements and the module rename.
There is no verification here of the directive language, arbitrary
generated theories, Pure conversion, sorts or Isabelle proof-term replay.

[hol]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOL.thy
[choice]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Hilbert_Choice.thy
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L275-L278
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3052-L3068
[checker]: ../../../Silmaril/Logic/Lem/Library/Boolean/Thms.lean
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem
[product]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Product_Type.thy
[pairby]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/ocaml-lib/lem.ml#L6-L7
