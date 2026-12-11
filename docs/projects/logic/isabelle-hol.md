# Isabelle/HOL object logic and Lem library primitives

For [a whole linked program](lem-isabelle.md), the general compiler keeps
each Lem reference in a typed slot. This guide explains how to replace
slots by Isabelle/HOL operations and prove that the values agree.
Here `Native` denotes Silmaril's [object theory](#what-the-theory-presents)
over the shared HOL terms. External checks use Isabelle2026.

* [Derive a Boolean judgment](#a-parsed-boolean-proof) or
  [write it in Lean](#write-a-checked-object-judgment).
* Interpret [equality and products](#equality-and-products),
  [functions](#function-equality-in-a-linked-definition) or
  [options and maps](#optional-results-and-partial-maps).
* Transport [regular](#simultaneous-regular-datatypes) or
  [indexed](#simultaneous-indexed-datatypes) datatypes. For indexed groups,
  see [finite specialization](#opt-in-finite-ground-specialization),
  [guarded matches](#check-a-saved-pattern-match) and
  [uniform matches](#uniform-matches-above-a-closed-recursive-core).
* Use function fields with infinite domains at [fixed](#function-fields-with-infinite-domains) or
  [changing](#changing-assignments-under-a-function-field) parameter assignments.
* Compare [emitted kernel terms](lem-emitted.md) or [reproduce the checks](#reproduce-the-checks).

## A parsed Boolean proof

```lem
open import Bool
let by_eq (p : bool) (q : bool) = imp (equiv p q) (imp p q)
assert equality_use : by_eq true (not false)
```

[The Lean example](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Example.lean)
uses the [Boolean compiler](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Inline.lean)
on the open body. Its output needs no user constants. The two innermost
variables become free HOL names 0 for `q` and 1 for `p`. The keys are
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

Use [`isa_deep%`](isabelle-quotations.md) for the same judgment as
typed syntax. The quoted names below refer to the two free variables
of the proof tree.

```lean
module
import Silmaril.Logic.Isabelle.HOL.Quotation.Thms
import Silmaril.Logic.Isabelle.HOL.Native.Derivation

open Silmaril.Logic Silmaril.Logic.Isabelle
open scoped Silmaril.Logic.Isabelle.HOL.Quotation

def transport (S : Institution.Metatheory.HolSig) : Pure.Sentence S :=
  isa_deep%[S; p :: bool := 1, q :: bool := 0 | Trueprop (p = q ⟶ p ⟶ q)]

example (S : Institution.Metatheory.HolSig) :
    Derivation.Proof (HOL.Native.theory.obj S) ∅ [] [] (transport S).val :=
  HOL.Native.transport HOL.Native.includes (S := S)
    (HOLLight.HasType.fvar 1 (A := .bool) trivial) (HOLLight.HasType.fvar 0 (A := .bool) trivial)
```

When composing [quotations](lem-isabelle.md#use-the-shallow-api),
`⟶ᵢ` builds a HOL Boolean. `⟹ᵢ` builds a Pure implication.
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

[`Native.theory`](../../../Silmaril/Logic/Isabelle/HOL/Native/Defs.lean) joins the [four schemas](isabelle-institutions.md) with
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
| [`Boolean.installed_eval`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Adapter.lean) | For the general library linker, use the actual key and scheme, designated carriers, and the symbol realization supplied by [`Library.Adapter.installed`](../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean). The same curried term denotes the encoded runtime reference. |
| [`inline?`, `Inlined.eval_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Boolean/Thms.lean) | The executable pass accepts Boolean literals, Boolean locals, saturated applications of the six Bool symbols and the Boolean instance of the data conditional. Erasure identifies the original source term. Corresponding locals give equal values, including false. |
| `Inlined.valid_iff`, `compare`, `extended_iff`, `runtime_iff` | Both directions hold for validity, the generic linked compiler, and transport through checked world extensions. The runtime comparison uses the original designated carriers. |
| `Inlined.transfer` | A proof tree and validity of its additional global premises in one expanded model imply the source conclusion for every local assignment. |
| `conditional_eval` | For an arbitrary result type, supply an equivalence at this assignment and evaluations of the guard and two arms. |
| [`all_eval`, `every_eval`, `someWhere_eval`, `singleton_eval_of_embedding`](../../../Silmaril/Logic/Lem/ToIsabelle/Quantifiers.lean) | Unbounded quantification uses a carrier bijection and pointwise predicate agreement. Singleton membership needs only an injection and a [source equality test](lem-sugar.md) certified by `Sugar.EqualityAt`. |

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

Both kinds of signature remain available to the type checker.
[Library.Basic.unavailableImport](../../../Silmaril/Logic/Lem/Library/Basic/Thms.lean)
excludes a shallow value at any spelling that resolves to the key,
provided the final runtime and the type-only registry are disjoint.

[The equality bridge](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Equality.lean)
proves an exact criterion for replacing a *curried* comparator by HOL
equality. At the chosen type assignment, it must return true exactly on
equal inputs. `selected_iff` applies this test to the dictionary selected
by the [class compiler](lem-classes.md), assuming the standard data
operations. A method's spelling does not imply this law. For a lawful
comparator, `compare_iff` compares the original translation with the
equation compiled in a frame containing only the two operands' references.

For `Basic_classes.unsafe_structural_equality` the
[library](../../../Silmaril/Logic/Lem/Library/Basic/Operations.lean)
proves the law by quantifying over all Boolean predicates. In particular
the predicate recognizing the first operand distinguishes it from every
unequal second operand. This is classical at function types.
[`Basic.installed_eval`](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Adapter.lean)
takes the realization and lookup at the canonical key and scheme. It
transports the entire function to the object equality constant under a
carrier bijection at the chosen assignment. `installed_compare` removes
the outer comparison's slot and preserves the family judgment at all
assignments. The operands can still contain linked references.
[Inlining](#inlining-a-resolved-equality-instance) also handles partial
applications and uses inside other expressions.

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
both factors. `Basic.pairBy_eval` proves agreement with the separate
Core algorithm on encoded pairs even for arbitrary component comparisons.
It requires the supplied HOL functions to implement those comparisons
on the images of the injections. The [prover policy](../../../Silmaril/Logic/Lem/Library/Basic/Thms.lean)
records the specification of `pairEqualBy` without publishing a symbol.

[The congruence proof](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Congruence.lean)
uses HOL type variables for the two components. Its one local premise
is `Trueprop (y = z)`. Apply `Native.argCong` to `Pair_Rep x` to
derive `Trueprop (Pair_Rep x y = Pair_Rep x z)`. Reflexivity, equality
reflection and Pure substitution suffice. `result_iff` identifies the
conclusion at each assignment with equality of the two pairs.

The [rule quotations](../../../Silmaril/Logic/Isabelle/HOL/Native/Rules.lean),
product quotations, `pairByQuote` and this proof tree are executable. Their
runtime data are terms, formulas and inference steps. The
[audit](../../../Silmaril/Logic/Lem/ToIsabelle/Audits.lean) builds the
tree and checks its substitution step and exact conclusion, including the
indices under the four lambdas. No carrier, equality test or choice
procedure is needed to construct them.

### Transfer to parsed library clients

The [linked example](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Parsed.lean)
checks selected Eq declarations, Isabelle infix directives, both class
overrides and the unavailable pair specification. The small Bool import
uses a conditional for `not`. `not_eq` proves agreement with the shared
Bool operation. The example omits the default instance and tuple factories.
`Example.Checked.imported`, `products` and `via` check linkage with
the type table and primitive basis left abstract. They take a
`Sugar.Full` inclusion in that basis. Its symbol map builds the body and
its proof requires agreement with full predicate quantification. The
specialized example supplies `Indreln.Compile.quantifierModel` afterwards.
Applying the resulting equality to arbitrary functions is noncomputable.
One client includes the following declarations.

```lem
open import Basic_classes
val sameRight : forall 'a 'b. 'a -> 'b -> 'b -> bool
let sameRight x y z = unsafe_structural_equality (x,y) (x,z)
assert ext_test : sameRight false (fun (b : bool) -> if b then true else false) (fun (b : bool) -> b)
```

The [transfer theorems](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Thms.lean)
identify the resolved symbol with the compiled Leibniz body.
`sameRight_iff` compares the linked result with the Pure judgment at
the two given carriers. `sameRight_of_eq` applies the congruence proof.
For `ext_test`, function extensionality and two Boolean cases discharge
its premise. `methods_eval` lowers the parsed constrained methods
`viaEq` and `viaNe` to equality and its negation for **any** dictionary
contents. This follows from the selected inline overrides.

```lean
module
import Silmaril.Logic.Lem.ToIsabelle.Basic.Thms

open Silmaril.Logic.Lem.ToIsabelle.Basic.Example

example : extTest.Holds := extTest_holds

example (f g : Bool → Bool → Bool) (tag : Bool) :
    viaEq bit f g tag false true = false :=
  Bool.eq_false_iff.mpr (mt (viaEq_iff bit false f g tag true).mp Bool.false_ne_true)
```

`extTest_compare` equates the native judgment at the two functions with
consequence from no premises for the translated named claim in
`Development.isabelle`. The source contract admits the designated runtime.
`counter_invalid` refutes the corresponding claim for unequal pairs.
These results concern the checked definitions and that model class.
The native proof has one local premise and no global premises.

For external replay, generate Bool and Basic_classes in separate Lem
invocations with auxiliary levels `all` and `auto` respectively.
With Lem's `-auxiliary_level all`, Isabelle2026 rejects two additional
statements before proof checking. In `Lem_basic_classesAuxiliary.thy`
the inner syntax error is at `≠ y` (line 63). In
`Lem_maybeAuxiliary.thy` it is at `¬ (mb = None)` (line 127).
Neither original statement has a theorem object. In a separate theory
importing the generated definitions these parenthesized statements
have oracle-free proofs.

```isabelle
lemma unsafe_structural_inequality_def_lemma:
  "\<forall>y x. (\<not> (x = y)) = (x \<noteq> y)"
  by auto

lemma isJust_def_lemma:
  "\<forall>mb. (case mb of Some _ => True | None => False) = (\<not> (mb = None))"
  by (simp split: option.splits)
```

The printed `by auto` on the parenthesized second statement leaves the
obligation to exhibit `y` with `mb = Some y` when the case returns true.
The split resolves it. These proofs concern the two new propositions.

Isabelle2026 checked the generated client definitions
and the two product assertions. On that release the generated
`by ((auto; fail) | normalization)` uses the
`normalization_by_evaluation` oracle for both product assertions and
`ordering_cases_0` through `ordering_cases_2`. Disabling `quick_and_dirty`
and `skip_proofs` does not exclude this oracle. In a separate session
with the same definitions and statements, use
`by (simp add: sameRight_def fun_eq_iff)` for the product claims and
`by (simp add: ordering_cases_def)` for the ordering claims.
`thm_oracles` then lists no dependencies. The `QualifiedAuxiliary` proof of the
deliberately false `counter` fails with the remaining goal `False`.

### Importing the Tuple library

The [Tuple bridge](../../../Silmaril/Logic/Lem/ToIsabelle/Tuple/Thms.lean)
checks the four representations in [tuple.lem][tuple] together with
the intrinsic pair constructor and the installed [structural equality][basic].
`Tuple.check? p .fst` accepts an individual import in a standard Isabelle
link `p`. `Tuple.imports? p` collects all six.

| Lem operation | Isabelle kernel constant |
| --- | --- |
| `unsafe_structural_equality` | `HOL.eq` |
| Pair syntax | `Product_Type.Pair` |
| `Tuple.fst`, `Tuple.snd` | `Product_Type.prod.fst`, `Product_Type.prod.snd` |
| `Tuple.curry` | `Product_Type.curry` |
| `Tuple.uncurry` | `Product_Type.prod.case_prod` |

The [import checker](../../../Silmaril/Logic/Lem/ToIsabelle/Tuple/Imports.lean)
checks the selected printer job in its saved scope and resolves the canonical
key and rank-one scheme. For the four Tuple definitions it compares the unfolded
body with a typed data term whose equation is proved for every type model.
Equality uses `Basic.structural?` and the constructor uses the data basis law.
`Imports.encodes` shows that restricting the expanded runtime along this
link gives exactly `Tuple.native`. Its six entries are functions independent
of the source claims. Checking does not evaluate equality or enumerate a carrier.

[Product_Type.thy][product] defines the product by a typedef.
[The coordinate laws](../../../Silmaril/Logic/Lem/ToIsabelle/Tuple/Coordinates.lean)
transport entire functions to that subset, including `curry_def` and
`case_prod_unfold`. For given bijections on the factors, `pair_iff`
characterizes the unique product bijection that preserves the constructor.
This matters because the frame compiler represents a product by a ground
operator whose carrier alone does not fix the projections.

For example, consider the library lemma

```lem
lemma curry_uncurry: (forall f xy. uncurry (curry f) xy = f xy)
```

[The comparison](../../../Silmaril/Logic/Lem/ToIsabelle/Tuple/Claims.lean)
checks the normalized source matrix and its full local context.
`curry_uncurry` and `uncurry_curry` have an unused result-type Eq dictionary
under Isabelle selection. For `fst_snd`, the two factor dictionaries
do not determine the test. The selected pair instance packs structural
equality and its negation. The checker reconstructs the method projection
and the extra locals. The proof uses the dictionary projection law and
inhabitedness of the unused dictionary types.

Given `some m` from `Tuple.compareLaw? p imports .curry_uncurry`,
`m.proved` proves the actual named obligation in the linked runtime.
`m.iff` compares it with satisfaction in the native table.
`m.represented_iff` allows an independent HOL model per type assignment
with bijections that preserve Booleans, application and the used operations.
The slot equations are essential for such a model.

[The parsed client](../../../Silmaril/Logic/Lem/ToIsabelle/Tuple/Example.lean)
uses `let inline keep (b : bool) = fst (b, false)`. For a three-declaration
import, Lean proves the typed expansion, proves `keep true` and refutes
`keep false`. `Example.decoded` checks the positive proposition in the
[ground readback format](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Defs.lean).
`Example.client?` constructs the shared certificate using symbol comparison
for the anonymous constructor. `Imports.native_value` applies to a checked
definition or claim, and `claim_iff` needs contracts only for the instances used.

With a built [Lem checkout][tuple] and Isabelle2026 on the path, run

```sh
sh tests/lem/isabelle_tuple/replay.sh /path/to/lem
```

The [replay](../../../tests/lem/isabelle_tuple/replay.sh) checks the hashes
of the complete Bool, Basic_classes and Tuple files. It tests acceptance
and rejection in Lean with the [interpreter-only logical supply](../../../tests/lem/library/numbers/Logical.lean).
It builds the generated Tuple and positive client auxiliaries without proof
skipping or quick mode. Isabelle compares the four theorem propositions
to the Lean matrices with explicit object quantifiers, sorts and bound
indices, allowing renaming of bound variables. All four have empty
transitive oracle lists. The replay omits the false assertion and does
not load the Basic_classes auxiliary theory.

The full-file acceptance tests and Isabelle comparison are external
checks. Lean proves the implications from successful comparison and
the small client results. It does not certify the printer, the ML
export of the test matrices, arbitrary theorem objects or every library
claim. The syntactic tests can decline equivalent implementations.

## Function equality in a linked definition

[HOL.thy][hol] states `ext` with pointwise equality as its premise and
equality of two lambda abstractions as its conclusion. The
[client](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Functions/Defs.lean)
compares exactly those abstractions.

```lem
open import Basic_classes
val coincides : forall 'a 'b. ('a -> 'b) -> ('a -> 'b) -> bool
let coincides f g = unsafe_structural_equality (fun x -> f x) (fun y -> g y)
assert diagonal : coincides (fun (b : bool) -> if b then (true,b) else (false,b)) (fun (b : bool) -> (b,b))
assert fails : coincides (fun (b : bool) -> (b,false)) (fun (b : bool) -> (b,b))
```

The Lean import selects the structural specification and Isabelle infix
from [Basic_classes][basic]. `Functions.linked_ok` certifies the source
link with the basis and quantifier map still abstract. The
[shared compiler](lem-verified-targets.md) unfolds `coincides` up to the
resolved printer sites. `syntax_eq` checks the entire typed body with
`World.symbolEq`, including the type arguments.
`retained` identifies the sole remaining reference, and `emitted`
gives the checked HOL syntax including every binder index.

The [Pure proof](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Extensionality.lean)
uses one global premise. At a ground function type `C` it equates
HOL equality with the retained constant at `C → C → bool`.
`extProof` substitutes through the two function binders of `ext`.
The pointwise premise remains inside the implication. This premise
requires equality at every input, even when the domain is infinite.

The [model checks](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Slots.lean)
justify the global premise. They require the library realization, the
lookup of the canonical key and an exact match of the instantiated
reference in the frame. `equation_iff` checks a single constant in an
independent model. `equation_valid` shows that **every** representation
satisfies the equation. Given bijections for the ground carriers,
`Functions.independent` makes its validity necessary and sufficient for a
representation of this definition. Other frames may need more equations.
The bijections can vary with the assignment. Surjectivity on the domain
lets the source pointwise hypothesis cover every target input.

The [transfer](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Functions/Thms.lean)
gets the equality law from the actual installation. A model exists at
every assignment. `coincides_iff` transfers the Pure conclusion and
uses the law for the converse. The diagonal claim follows by Boolean
cases. The other claim fails at `true` in the second component of the
pair. `outcomes` gives both results in the pinned Isabelle room.

### Inlining a resolved equality instance

To compile a term `t` using HOL equality directly, call
[`Basic.Inline.checked w.symbolEq c A t`](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Inline/Defs.lean)
with the linked world `w`, its structural comparator `c` and the chosen
Core type `A`. `Inline.sentence` wraps a Boolean result in `Trueprop`.
The original locals become free names. Validity quantifies over them.

The pass uses `sameRef` to compare the scheme, symbol and type arguments
of each occurrence. It abstracts confirmed matches as a single local,
compiles the abstraction with the ordinary HOL compiler, then substitutes
the native equality constant for the bound variable. `residual` proves
that the resulting binding keeps precisely the unmatched occurrences
in order. This includes other instances of `c` and symbols the checker
cannot compare. The pass uses no decision procedure for equality of
the values in the program.

The [correctness theorems](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Inline/Thms.lean)
require a realization of `Op.structural` and lookup of `c` at its canonical
key. For a [standard logical link](lem-standard.md) `d`,
[`Basic.structural? d`](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Standard.lean)
returns the symbol with both proofs. It checks the specification job and
its scope, then uses `Standard.Linked.structural`. An optional public
spelling may resolve through a re-export. A missing installation, wrong
key or wrong scheme yields `none`. The [audit](../../../Silmaril/Logic/Lem/ToIsabelle/Audits.lean)
checks the standard link and comparator lookup on the same two files for
any certified full predicate interpretation.

`denote` preserves the whole value in any representation of the
remaining slots. `valid_iff` reflects and preserves Boolean judgments,
and `compare` relates the two translations at every type assignment.
`named` first unfolds a linked claim up to the chosen references.
`of_proof` transfers a native Isabelle derivation given its extra
premises in the expansion of the residual binding.

For [`coincides`](../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Functions/Inline.lean),
`Functions.emitted_native` gives the two outer lambdas and the equality
of the two inner abstractions. `native_value` needs only bijections for
the ground carriers. The binding has no user constants.

```lean
module
import Silmaril.Logic.Lem.ToIsabelle.Basic.Functions.Inline

open Silmaril.Logic.Lem.ToIsabelle.Basic

example : (Functions.nativeBinding Example.basis Example.full).refs = [] :=
  Functions.noSlots _ _

example : (Functions.diagonal Example.basis Example.full).Holds :=
  Functions.diagonal_holds _ _

example : ¬ (Functions.fails Example.basis Example.full).Holds :=
  Functions.fails_false _ _
```

For an independent replay, save the client as `eta.lem` and generate its
theory with `lem -isa -auxiliary_level auto eta.lem`. Use the complete
Bool and Basic_classes imports as above. Isabelle2026 simplifies
`coincides_def` to `coincides ?f ?g = (?f = ?g)`. The generated proof of
`fails` leaves the goal `False`. In a separate theory importing `Eta`,
the following proofs have no transitive oracle dependencies. The
generated `diagonal` proof uses `normalization_by_evaluation`. Its
`Thm.full_prop_of` is identical to that of the independent proof.

```isabelle
lemma definition_native:
  "coincides = (\<lambda>(f :: 'a \<Rightarrow> 'b) g. (\<lambda>x. f x) = (\<lambda>y. g y))"
  by (rule ext, rule ext, simp only: coincides_def)

lemma comparison: "coincides f g \<longleftrightarrow> (\<forall>x. f x = g x)"
  by (simp add: coincides_def fun_eq_iff)

lemma applied: "(\<And>x. f x = g x) \<Longrightarrow> coincides f g"
  unfolding coincides_def by (rule ext) simp

lemma diagonal:
  "coincides (\<lambda>b::bool. if b then (True,b) else (False,b)) (\<lambda>b. (b,b))"
  by (rule applied) auto

lemma failed:
  "\<not> coincides (\<lambda>b::bool. (b, False)) (\<lambda>b. (b, b))"
  by (simp add: comparison) (rule exI[of _ True], simp)

thm_oracles coincides_def definition_native comparison applied diagonal failed
```

Isabelle prints `definition_native` as `coincides = (=)`. Before eta
contraction, the typed right-hand side from `Eta.thy`, abstracted over
`f` and `g`, agrees up to bound names with the binders and `HOL.eq`
in `Functions.nativeSyntax`.
The Lean proof covers the checked definition and the linked judgments.
It does not verify printing, Isabelle's tactic implementations or the
full library in Lean.

## Optional results and partial maps

[Isabelle's Option.thy][option] declares a datatype. In the checked HOL
term language, [`Native.Optional`][optional] represents `None` by the empty
predicate and `Some x` by the singleton predicate of `x`. This is an
injective implementation of the constructor and case equations. It
doesn't replay the Isabelle datatype package. A predicate true at two
distinct points is outside the image. The [checked `domainQuote`][option-domain]
recognizes exactly the empty predicate and the singletons. `all_eq`
guards universal quantification by implication and `ex_eq` guards
existential quantification by conjunction. Both recover the quantifier
over the entire datatype `Optional.carrier A`.

| Isabelle operation | Executable quotation | Agreement |
| --- | --- | --- |
| `None`, `Some` | `noneQuote`, `justQuote` | `Maybe.nothing_eval`, `Maybe.just_eval` compose the checked nominal layout with an injection of payloads. |
| `case_option d f o` | `caseQuote` | `cases_rep` gives the two branches. `cases_map` and `cases_bind` give the corresponding map and bind equations. |
| `Option.the` | object selection | `selector_some` recovers the payload. No equation on `None` is used. |
| [`Function_extra.THE`][the] | `uniqueQuote` | `theOpt_rep` implements [`The_opt`][description] for every description operator with the singleton law. |
| [`Map.lookup` and `Map.union`][map-lem] | application and `addQuote` | Lookup applies the map to the key. Addition uses the second map on a conflict, as in [Map.thy][maps]. |

The [parsed client][parsed-maybe] relinks the shared, unmodified
[Maybe declaration pairs][maybe-slices] with Isabelle selected, using
the checked allocation and pattern linker. `cases_eq`, `isJust_eq` and
`isNothing_eq` identify the entire functions with the previously checked
HOL-selected exports. The three evaluation theorems justify
`case_option`, inequality with `None` and equality with `None` for
arbitrary payloads. They require only agreement of the case function
on the encoded inputs. This link covers a source slice.

### Importing Maybe and Basic_classes.ordering

Use the [constructor lookup][variants] for a Standard Isabelle link.
It checks the top-level variant declaration and compares the whole
allocated group, including every tag and field. `Standard.Linked.datatypes`
supplies the final constructor equations. A name in a different module
or a permutation of the tags cannot justify these imports.

```lean
module
import Silmaril.Logic.Lem.ToIsabelle.Maybe.Thms
import Silmaril.Logic.Lem.ToIsabelle.Basic.Order

open Silmaril.Logic.Lem ToIsabelle

def optionImports {ss} (d : Standard.Linked .isabelle ss) :=
  Variant.exports? d Library.Structural.Maybe.schema

def orderingImports {ss} (d : Standard.Linked .isabelle ss) :=
  Variant.exports? d Basic.Order.schema
```

For a result `some g`, `g.property.layout` realizes the group in the
final world. `g.property.atSymbol` takes a constructor name, its tag
and a canonical lookup and gives the injection law at **every** pointed
assignment. The check needs no evaluator for polymorphic operations.

| Qualified Isabelle2026 constants | Lean interpretation and evidence |
| --- | --- |
| `Option.option.None`, `Option.option.Some` | [`Maybe.installed_none`, `installed_some`][option-imports] interpret `Nothing` and `Just` in the full linked world. `encoded_none` and `encoded_some` give their values in the shared HOL frame. |
| `Option.option.case_option`, `Option.option.map_option`, `Option.bind` | [`Maybe.Parsed.case_option`, `map_option`, `bind`][option-operations] transport the entire functions of the pinned slices, including arbitrary continuations. `fromMaybe` uses `case_option` with `Fun.id`. |
| `HOL.eq` | `Basic.comparator_iff` characterizes native equality. `Maybe.Parsed.equality_iff` requires precisely that the supplied payload method of `maybeEqualBy` recognize equality. For a prover override by structural equality use `Basic.structural?` and the law of the resolved symbol. |
| `Lem_basic_classes.ordering.LT`, `.EQ`, `.GT` | [`Basic.Order.installed`, `encoded`][order-native] interpret each exported constructor. Isabelle generates this datatype locally. |
| `Lem_basic_classes.ordering.case_ordering`, `Lem_basic_classes.ordering_cases` | `Basic.Order.test` interprets the generated tag tests. `cases_eq` identifies the nested conditional in [Lem][order-source] with `case_ordering lt eq gt r`. The defined function takes `r` first. |

The [option coordinates][option-coordinates] compose the shared nominal
view with a payload bijection. `constructors_iff` says exactly which
bijection on the option atom preserves both constructors. `match_eq`
uses a selector only after a successful tag test. `embed_eq` connects
these coordinates to the deep predicate implementation.
`Maybe.elim_iff` and `Basic.Order.elim_iff` reduce equality with a
native case function to one equation per constructor, quantified over
all payloads of `Just`.

For a native readback, check the qualified identifier and **complete**
type. [`Variant.slot_iff`][variant-slots] uses the slot value and compatible
carrier conversions to reduce a check in `Representation.ofAtoms` to
the operation equation at the composed substitution. Function inputs
travel through the inverse conversion. `every_eq` and `someWhere_eq`
transport the full unbounded quantifiers along a bijection. Use
[`represented_valid`][represented] at each assignment to compare Pure
validity with truth at all local environments. The carriers and their
conversions may depend on the assignment, including points and phantom
arguments.

For a different development, the [generic operation laws][option-coordinates]
require the corresponding branch equations. In particular, checking the
ordering schema does **not** verify a user definition of `ordering_cases`.
Check its body and dependencies before using `cases_eq`. For actual kernel terms, see the
[58 obligations of the Maybe link](lem-emitted.md#all-58-obligations-in-the-kernel)
and the [joint model checks](lem-emitted.md#joint-models-and-signature-reducts).

[variants]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Thms.lean
[variant-slots]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Slots.lean
[option-imports]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maybe/Imports.lean
[option-operations]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maybe/Thms.lean
[option-coordinates]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maybe/Coordinates.lean
[order-native]: ../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Order.lean
[order-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L123
[represented]: ../../../Silmaril/Logic/Lem/ToIsabelle/Comparison.lean

### Unique description

[`Maybe.installed_eval`][maybe-native] uses a realized declaration and
canonical symbol lookup. Its target term represents the set of unique
witnesses. This set is empty when there are no witnesses or several.
For a proper embedding of the input type, the predicate must agree on
the image and every target witness must be in that image. A bijection
discharges the second condition. `Maybe.extra_witness` shows why
agreement alone fails for the constantly true predicates on unit and
bool. No search or decidable equality on the payload type is required.

### Linked map operations

[`Maps.table`][map-native] represents a partial function by its graph.
The key representation is a bijection and the value representation an
injection, chosen per type assignment. `table_injective` also lets
`Basic.equal_eval` compare entire maps extensionally.

[`Client.lookup_realized`][collection-client] supplies the actual option
codec and realization from a Standard job check. `Maps.lookup_eval`
identifies the result of the resolved export after applying its dictionary
and decoding the option. `Maps.union_eval` takes the checked installation
and canonical key of the export directly in any Standard Isabelle link.
Both proofs compare values pointwise using the operand evaluations.

### Independent Isabelle check

With [Lem at the pinned revision][maybe-lem] and Isabelle2026 on PATH, run

```sh
sh tests/isabelle/lem-options/replay.sh /path/to/lem
```

The [test][option-test] imports the unchanged LemExtraDefs theory.
It checks the option representation, guarded binders, choice on a
singleton, overlapping maps and the three cases of unique description. It
checks all 19 theorem objects for premises, hidden hypotheses, extra
sorts, pending unification pairs and transitive oracles, and prints
the full typed propositions. The script verifies the helper's hash and
release revision and disables quick mode and proof skipping. It needs
no AFP session.

## Simultaneous regular datatypes

The [regular group bridge][regular] uses the [Standard allocation](lem-datatypes.md).
All members share a parameter and width profile. Recursive positions may
nest under products and lists. Other fields, including previously imported
nominal types, are external leaves.

```lean
module
import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked

open Silmaril.Logic.Lem ToIsabelle Variant.Regular

def groupModel {H : Datatype.Header} {G : Datatype.Group H} {D : Core.TypeModel}
    (h : G.Realizes D) : Target G.fragment :=
  ⟨D, table h (nativeLeaves D)⟩
```

The [carrier][regular-defs] is the shared finite, sorted tree at the chosen
leaf types. `out` is a bijection to a constructor tag and its ordered
arguments. It exposes ordinary products and lists between recursive
occurrences. `ctor` inverts it. `cases` applies the selected branch to
those arguments. The [transport laws][regular-laws] give the following
ways to use the model.

- `coordinates` uses the checked group realization and leaf bijections
  at **one** pointed assignment and width vector. Relabeling preserves
  identity and composition. `make` and `split` commute with these
  coordinates. Different specializations can use different carriers.
- `cases_curried` applies each branch at its declared arity.
  `cases_hit` relates a successful pattern test and selector to this case.
  `elim_iff` characterizes any other candidate eliminator by its behavior
  on the injections. `fold` transports a simultaneous structural fold,
  visiting recursive positions even inside a list of products.
- The [table][regular-table] defines all seven Core operations from this
  decomposition. On a tag mismatch the total selector uses Core's chosen
  points. A proof about an independent HOL selector needs agreement only
  on the matching tag if the selector is guarded.
- `Variant.exports?` uses Standard's top-level singleton check.
  `simultaneous?` checks the allocation and an installation job at the
  exact lexical path, including nested modules. Both yield the shared
  `Standard.Variant.Exported` witness. With an existing `Declared`
  witness, use `ofDeclared` with ordered names and `UniqueAt`.
  `requested` handles
  published curried constructors at the full substitution, `sized` the
  numeric families, and `operation` anonymous pattern primitives.
- `reduct` identifies the group's table inside the final linked model.
  `judgment_iff` preserves and reflects every well-formed Pure judgment
  along that inclusion. `linked_iff` does the same for translated Core
  sentences. The proof uses no per-constructor semantics hypothesis.

[Run the comparison][regular-test] from the repository root with a built
[pinned Lem](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
and [Isabelle2026](https://isabelle.in.tum.de/repos/isabelle/rev/096842708b28) on the path.

```sh
sh tests/lem/isabelle_variant/replay.sh /path/to/lem
```

The test links the complete Bool and Basic_classes files before [Grove][grove].
`Fork` takes one product containing a tree and a list of branches.
`Link` takes an ordering and a tree as two arguments. The [client][grove-client]
uses both and instantiates `request` again at the tree type.
[Lean][grove-check] compares all three linked bodies. On success it
identifies the entire native request, including `GT`, and proves
`pick d (request x) = x` and `pick (request d) (twice x) = request x`
in the Isabelle room for every assignment. Changing the tag, reversing
the list pattern or splitting the product into two fields still links
but fails the comparison.

[Isabelle][grove-inspect] independently checks the unmodified generated
theories, compares the two definition equations and two client laws with
the expected typed propositions, and inspects all 21 theorem objects.
The replay checks a digest of their qualified names and complete terms
and requires empty transitive oracle lists, no premises, hidden hypotheses,
extra sort hypotheses or pending unification pairs.

The Lean proof establishes satisfaction in the linked interpretation.
Checker success on the full files is observed by running the test.
Neither the Isabelle datatype package nor the Lem printer is verified here.
A different prover model still needs compatible slot values and carrier
conversions.

[regular]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Regular/Linked.lean
[regular-defs]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Regular/Defs.lean
[regular-laws]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Regular/Thms.lean
[regular-table]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Regular/Model.lean
[regular-test]: ../../../tests/lem/isabelle_variant/replay.sh
[grove]: ../../../tests/lem/isabelle_variant/grove.lem
[grove-client]: ../../../tests/lem/isabelle_variant/client.lem
[grove-check]: ../../../tests/lem/isabelle_variant/Check.lean
[grove-inspect]: ../../../tests/lem/isabelle_variant/Inspect.thy

### Function fields with infinite domains

```lem
type tree 'a = Leaf | Fork of ('a -> tree 'a)
let tip : tree (list bool) = Fork (fun _xs -> Leaf)
let crown : tree (list bool) = Fork (fun xs -> match xs with | [] -> Leaf | _ -> tip end)
```

The [Canopy client](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Example.lean)
matches `crown`, applies the function to a list, then checks for `Leaf`.
`read_eq` proves that the linked definition recognizes exactly the empty
list. `whole` identifies both original assertions in one checked source
tree. The assertion on `[]` holds and the one on `[true]` fails.

Use `Datatype.Positive.Branching` when the domain has no finite enumeration.

1. [`elaborate path env ds`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Source.lean)
   checks expanded fields of simultaneous regular variants. A new head
   may occur under products, lists and arrow results. It must retain
   its parameters and widths. No new head can occur anywhere in an
   arrow domain or inside an old nominal argument such as `set tree`.
2. `batch.prepare base` installs all members over one external table.
   Alternatively supply a table with a proof of `Labels.Realizes`.
   [`plan.withPatterns target`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Link.lean)
   rechecks the entire schema in scope and installs the original curried
   schemes or numeric families. For successive groups, see
   [linking branching declarations](#linking-branching-declarations).
3. [`plan.reader target`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Whole.lean)
   checks saved bodies and strict matches. `declaredIn` recovers the
   constructor meanings after subsequent jobs. For a matched goal,
   `Prepared.realized` supplies the interpretation law of
   [`GoalTree.targets`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Meaning.lean).
   This gives both directions of entailment in the HOL4 and Isabelle
   rooms restricted to the designated runtime.

The [W-type](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Defs.lean)
has a subtree at **every** input. For inhabitation alone a constant
function suffices. Conversely, a domain point selects a child.
`Labels.check_iff` proves the finite recipe test exact at each small
pointed Core assignment, with fresh distinct heads. The recipe uses a
product at this slot. The Core type remains an arrow, and
[`apply_field`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Model.lean)
computes its application. [Induction and the unique fold](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Thms.lean)
visit all inputs pointwise. No finite node count or termination rule
for a Lem function body follows.

On the regular overlap with `Indexed`, align tags, slots, external
payloads and inputs, and check that each child returns to the chosen
assignment of its member. [`Finite.Alignment.carrier`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Finite/Thms.lean)
then gives a bijection preserving constructors, tests and selections
on hits. The [tests](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Tests.lean)
instantiate both readers on a Boolean product and reject a replacement
of the Canopy arrow by a product with the same inhabitation recipe.

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Positive.Branching.Tests
sh tests/lem/isabelle_branching/replay.sh /path/to/lem
```

The [independent replay](../../../tests/lem/isabelle_branching/replay.sh)
exports the checked string and builds the unmodified primary theory
printed by [Lem](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd).
[Inspect](../../../tests/lem/isabelle_branching/Inspect.thy) proves the
list law, the two signed observations and polymorphic `Fork`
extensionality. It compares the four typed propositions and requires
empty oracle lists and no additional hypotheses or premises. The
auxiliary theory includes the false assertion and is excluded. The
Lean theorems give no correctness guarantee for this text or Isabelle's
datatype package.

### Changing assignments under a function field

```lem
type tree 'a = End | Grow of ('a -> tree (list 'a))
let tip : tree (list bool) = Grow (fun _xs -> End)
let root : tree bool = Grow (fun b -> if b then tip else End)
```

In [Spire](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Example.lean),
`read` follows two guarded `Grow` branches. At the root the input is
Boolean. At the child it can be any Boolean list. The grandchild has
parameter `list (list bool)`. Lean proves `read b = b`. In each selection,
`whole` matches the saved definitions and both written claims. The
assertion on `true` holds and the assertion on `false` fails.

Use [`Branching.Changing.elaborate path env ds`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Source.lean),
then `Changing.prepare batch base` or supply a table with a proof of
`Labels.Realizes`. The same `plan.withPatterns` and `plan.reader` above
apply. This entry point uses a common parameter count and width count.
An indexed child supplies its own substitutions. Lists, products and
further positive arrows can enclose it. The expanded domain and the
child's type arguments must be wholly external to the current group.

* [Small carriers](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Small.lean)
  are the image of well-founded trees under observation at every finite
  depth. Each level retains all inputs. `Tree.ext` proves injectivity,
  giving a bijection onto that image. Arbitrary sequences of levels
  need not represent well-founded trees. The inverse uses choice.
  The executable recipe check needs neither this inverse nor an
  enumeration of instances or inputs. `check_iff` is exact for small
  pointed assignments and fresh distinct heads.
* [Induction and the unique fold](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Thms.lean)
  use the assignment computed at each child. The result type may vary
  with the member and assignment. No program termination rule follows.
  `joint` constructs one carrier table for two such groups if the
  second protects all earlier declared and external heads.
* [`Fixed.batch` and `Fixed.installed`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Fixed/Thms.lean)
  lift a regular declaration at identity substitutions and compare
  installations over the same base. For finite domains,
  [`Finite.Alignment.carrier`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Finite/Thms.lean)
  compares with `Datatype.Indexed` given matching tags, slots, payloads,
  inputs and corresponding child assignments at every instance.
  Both comparisons preserve construction, tests and selection on hits.
* For a set of matched source premises and a goal,
  [`Prepared.entails_iff`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Whole.lean)
  reduces consequence to implication between their original meanings
  at their lexical sites. The [tests](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/Tests.lean)
  compose it with HOL, HOL4 and Isabelle consequence in the rooms
  induced by the designated runtime. Other interpretations need
  their own agreement laws.

[Pinned Lem](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
accepts this string for both selections. Isabelle2026 (`096842708b28`)
rejects the unmodified `Spire.thy` at the datatype declaration with
`Wrong type arguments in recursive type "'a list tree" (expected "'a tree")`.
The HOL4 printer emits `Grow of ('a -> tree)`, omitting the changed
argument. No stock prover derivation or printer correctness is claimed.

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Tests
lake env lean --run tests/lem/isabelle_branching/Changing.lean /tmp/spire.lem
# Set LEMLIB to the pinned checkout's library and put its bin directory on PATH.
(cd /tmp && lem -isa -print_env spire.lem && lem -hol -print_env spire.lem)
```

### Linking branching declarations

The [two-file test](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/HistoryTests.lean)
imports `Demo.fan` into a mutual group. `Grow` takes a function on
`Demo.fan 'a`. Its result is `u 'a`, while `Later` recurs at
`t 'a (list 'b) (''n + 1)`. The two members have different numbers
of both type and size parameters.

1. Combine `Changing.arities path ds` for the original groups in
   `U := Profiles.named …`. Run `elaborateWith (Changing.described U)`
   on each. [`Batch.head_eq`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Source.lean)
   checks the resulting head against the source name and both arities.
   Each field retains its symbolic type in its parent's context.
2. Start with `Changing.prepare first base`. Use `first.env` for local
   names or `first.remember` for qualified names. The
   [history laws](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Changing/History.lean)
   give `next_safe second (prepare_within first base)` for `extend`.
   Repeat with `extend_within`. Every earlier member and external head
   keeps its entire pointed interpretation. For an independently built
   table, `rebase` requires this same agreement. Standard's
   [`Adapter.Protected.agrees`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Setup/Check.lean)
   supplies it when the protected list includes these heads.
3. Link the original files with `plan.withPatterns` in that **one**
   table. Each declaration needs a unique schema, the same symbolic
   layout in the current scope, and fresh, unambiguous constructor keys.
   Allocation alone makes no names visible. `Prepared.declaredIn`
   retains the final lookups. [`Labels.Published.family_eval`](../../../Silmaril/Logic/Lem/Datatype/Positive/Branching/Publication.lean)
   gives the curried constructor at every numeric and type assignment.

`Prepared C n` carries one primary schema and `n` additional groups.
The default is zero. The [nested-mutual client](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Whole.lean)
uses this singleton case and checks an unsized header, so its induction
theorem still refers to ordinary qualified constructor lookups.

The test reconstructs all bodies, including a guarded application at
width 3. For the two assertions about an imported value packed and
unpacked locally, `whole` proves that `yes` holds and `no` fails. Apply
`GoalTree.targets` with `Prepared.realized` for the designated target
rooms. Pinned Lem typechecks both files as imports under `-isa` and
`-hol`. This checks the source signatures only. The rule is opt-in,
separate from [Standard allocation](lem-datatypes.md). It requires
inhabitation recipes, and the source reader can decline a use even
when the mathematical family exists.

## Simultaneous indexed datatypes

A recursive edge can change the member, width vector and type arguments.
For example, these two Lem declarations are one group.

```lem
type vine ''w 'a = Leaf of 'a | Rise of ('a * knot (''w + 1) (bool * 'a))
and knot ''n 'b = Load of 'b | Back of list (vine 2 bool)
```

The [indexed bridge][indexed] uses [Standard's finite shapes and typed
payloads](lem-datatypes.md). Each recursive position inside a product,
list or realized positive nominal wrapper is interpreted at the assignment computed by **its own** label.
Assignments include distinguished points and phantom arguments. External
fields keep their Core carriers, including functions and old nominal
types. The representation needs no countability assumption, common
parameter profile or bound on the number of reachable instances.

The [shared coordinates][indexed-coordinates] start from a realization
`h : L.Realizes D` of the allocated labels in the type model.
`carrier h` identifies each nominal instance with its finite shapes and
payloads. `out L D` splits one node into a tag and ordered fields.
`field`, `args` and `callable` transport nested fields, vectors of
fields and curried functions. `canonical` proves that construction
commutes with these maps. `cases_hit` and `cases_curried` transport
guarded selection and exhaustive case analysis.

For an **exact** representation with the same external fields, there are two criteria.

- For constructor branches alone, `representable_iff` requires the fold
  from finite shapes to be **bijective at every member and assignment**.
  This is necessary and sufficient for a family of bijections preserving
  the constructors. By fold uniqueness those branches determine the maps.
- For an exhaustive bijective decomposition `View`, take its inverse as
  the injections. `fold_injective` reflects equality down every recursive
  position. Thus `view_iff` requires only **surjectivity** of the fold.
  Exhaustive one-step decomposition alone does not rule out infinite trees.

A [partial decoder][indexed-image] gives a third option. Supply target
constructor branches `b` and a readback returning the tag and fields
on every constructed node. It may fail on other values.
`fold_injective_of` uses the weaker condition of disjoint, injective
branches. `probe_fold` derives the complete guarded match on a
represented node. A hit returns fields with the children folded
at their own assignments. A miss returns `none`. There is no
restriction to finitely many assignments.

One successful readback need not validate the descendants.
`imageEquiv` identifies the source with the **range of the fold**
at each assignment. This is a mathematical validity predicate
which need not be decidable. `image_read` verifies the restricted
view against the supplied decoder. `forall_image` and `exists_image`
restrict quantification to that range. By `unrestricted_iff`,
transporting universal quantification for *every* predicate on the
full target requires surjectivity. `image_judgment_iff` uses the
restricted view in the same Isabelle room, with Core's defaults on
misses. It gives no satisfaction equivalence over arbitrary extra
target values.

The [shared link check][indexed-link] verifies an installation at the
lexical path and uniqueness of the **whole schema** at the ordered names,
excluding regular namesakes. `requested` uses the published constructor
at the composed type assignment. `sized` retains every admissible
numeric specialization. `operation` handles the anonymous pattern basis.
With Core's point on a wrong tag, equality of the whole table is equivalent
to preservation of the injections (`table_eq_iff`). A different convention
for unguarded projections requires a separate comparison.

Each finite frame gives typed HOL terms and a Pure judgment in the existing
Isabelle/HOL room. Its operation table comes from the decomposition.
`reduct` identifies this table inside the linked runtime.
`judgment_iff` and `view_judgment_iff` preserve and reflect satisfaction,
including for judgments outside the compiler image. `linked_iff` handles
translated Core sentences. `Variant.selection_equation` is a deep
projection law for open constructor arguments. These are semantic results
in a family of models. They do not generate a polymorphic Isabelle
`datatype` command or Isabelle kernel proofs.

### Indexed client and printer checks

The [kernel-checked example][indexed-example] links literal Vine and Client
files. `ground` lists every field of `vine 2 bool` and
`knot 3 (bool * bool)`. The pair edge increases the width and changes the
argument. The list edge returns to the original type. `equation` proves
`read (bud x) = x` for the linked symbols in the deep room.
`assertions` proves the first claim and refutes the deliberately false
`read fallen` on the back edge.

Run the [indexed replay][indexed-test] with the same Lem and Isabelle pins
as the regular replay.

```sh
sh tests/lem/isabelle_indexed/replay.sh /path/to/lem
```

The replay takes its source bytes from the Lean example. Both Standard
selections accept the original and return the same two Booleans even if
the width increment changes or the child arguments are swapped.
The original schema check rejects both changes. Selecting HOL in Standard
does not run HOL4.

Isabelle2026 rejects three unmodified Lem outputs at the declaration.

| Input | Diagnostic |
| --- | --- |
| Vine and its client | `Malformed command syntax` at line 10 of `Vine.thy`, starting with `datatype( ''w 'a) vine` |
| A recursive branch at a list argument | `Wrong type arguments in recursive type "'a list branch" (expected "'a branch")` |
| [Upstream v and w][indexed-upstream], with three and one parameters | `Mutually recursive types must have the same type parameters` |

The latter two errors come from Isabelle's [datatype package][indexed-package].
The width example fails before those checks.

### Opt-in finite ground specialization

The [target-neutral checker][ground-check] takes an indexed layout and
an ordered plan of closed instances, new local type names and constructor
suffixes. `resolve` checks the full nominal head of each `Core.Ty 0`
and retains equality with the requested type. `specialize` follows every
constructor field. A [route][ground-defs] records exact equality at each
child after evaluating the width expressions and substituting the closed
type arguments. Products and lists retain their structure. Even a child
under a possibly empty list must be in the plan. No instances are inferred.
A plan can contain several specializations of one head, distinguished by
constructor suffixes.

The checker rejects empty plans, duplicates, missing children, records,
shadowing of type heads, and arguments referring to types outside the
prior environment. It rejects recursive nominal wrappers, whose shape
the regular field grammar cannot encode. Earlier nominal types can still
occur in external payloads. The ordinary regular check supplies a finite
inhabitant of each new type. The default linker and the indexed model
continue to work independently of this opt-in path.

The [carrier theorem][ground-laws] takes the indexed and regular
realizations and agreement of the two type models on the earlier heads.
Installing the result over the source model supplies regular realization
and agreement automatically and retains the indexed realization.
`back` folds a regular value into the original carrier at its site's
own assignment. Simultaneous induction on indexed values gives exactly
one preimage at each applicable site. `member` is therefore an
equivalence, including for equality and quantification over all values
at that site. No identification of carriers at different widths or
different type arguments is required.

`back_make`, `test` and `select` commute with construction, tag testing
and selection on a hit. The [Standard export check][ground-exports]
matches the full re-linked group and `published` reads a named curried
constructor in these coordinates. `constructors` compares it with the
original indexed symbol in the linked pattern basis. The transported table uses
the indexed decomposition and the **regular** Core points on a miss.
`model_eq` identifies it with the regular model. The [Isabelle reduct
and satisfaction laws][ground-isa] apply to every Pure judgment and
translated Core sentence over that **specialized** signature. They
do not translate arbitrary programs or quantify over missing instances.

The [Vine specialization][ground-example] uses the actual group's
labels and the argument type of `Client.read`. Lean verifies the exact
bytes of the rendered Lem declaration against a certified parse,
the full re-linked schema, and agreement on the earlier heads.
It checks `read (bud x) = x` in both deep models. `read_returned`
also checks the specialized `read` on a regular `Rise (a, Back xs)`
for every Boolean and list. This proof constructs the argument with
the installed datatype. Lean also evaluates the actual assertions
`Client.hit` and `Client.miss` in both links. The second is false
at the published `Client.fallen`.

### Typed clients at the selected instances

The [client API][client-api] builds two intrinsic Core terms together.
It is independent of the target prover. Start with a `Types` pair for
each local variable, using `object` at a site in the plan and `prod`,
`list` and `arr` to form larger types. The carrier map goes from the
regular instance back to the indexed one. A function takes its argument
through the inverse map and its result through the forward map.

* [`named`][client-names] applies the original and generated constructors
  to the paired fields. The two Standard export certificates supply the
  equations. `original_key` identifies an ordinary source symbol.
  `publication_key` and `original_instance` identify a numeric family
  and its symbol at the site's widths, up to the erased scheme cast.
  `specialized_key` includes the plan's constructor suffix.
* `object_types` recovers the two nominal types, including the original
  widths and type arguments. `field_eq` identifies the coordinates at the two substituted field
  types with those built from the route. It retains each product and
  maps each element of a list. `caseField` tests a tag, passes one
  selected field to a handler on a hit, and returns the explicit
  fallback on a miss. `test` also works on nullary constructors.
  No equality of off-tag points is required.
* `Program.checked` recovers both terms by erasure and rechecking.
  `commutes` relates evaluation in every pair of corresponding
  environments. The environment map is onto, so `holds_iff`
  preserves and reflects universal closure. [`client_iff` and
  `client_equation_iff`][client-isa] lift this result to Isabelle
  judgments and open equations at the two expanded interpretations.

The constructor rules require realized layouts and agreement on prior
heads. The [library rules][client-lib] take certified inclusions for
data and lists. Explicit equality and universal quantification use
`Sugar.EqualityAt` and `Sugar.Full`, respectively. Comparing two terms
as an Isabelle equation or closing their context universally needs
neither symbol. The logical maps and the choice of named constructor
witnesses can be noncomputable. The checker for the plan and the
Standard linker run independently of those choices.

The [paired Vine client][client-programs] composes `Rise`, `Load`,
`Back` and `Leaf` from the original names and matches the nested
product with two guards. The [readback proofs][client-readback] compare
the paired computation with the linked `read (bud x)` for arbitrary
inputs. They also compare both closed evaluations with the actual
assertion bodies, which `parsed` retains. The higher-order equation
uses the linked functions and quantifies over all lists and Boolean
functions of those lists. None of these examples assumes a constructor
or a client equation.

These simultaneous elaborations use ground types. Comparing their
values does not identify the linked syntax trees.

### Translate an existing definition

Use [`checkSaved?`][saved-api] to compare two definitions at a single
qualified key. Supply a shape for the result, the plan's `Names` and
a list of certified reference bindings. The checker loads the two
`bodyAt` entries, requires monomorphic schemes at the requested types,
and runs [`translate?`][saved-translate] on the erased source alone.
It translates variables, Booleans, abstractions and applications, and
replaces registered global references. It then compares the generated
term with the erased destination. Symbol comparison includes the
scheme and **all** type arguments. Application checks the identity of
the domain's carrier map through its shape.

* [`checkSaved?_generated`][saved-law] proves that the translation
  yields the exact destination syntax. The certificate retains both
  `lookup` and `bodyAt` equalities. Its `program` uses those saved
  bodies and has the rechecking and satisfaction laws above.
* `Certificate.symbols` compares the linked values through the carrier
  equivalence, including entire functions. [`saved_value`][client-isa]
  gives the corresponding equation for two Isabelle body interpretations.
  [`Certificate.binding`][saved-bindings] makes the pair of published
  names available when translating a later definition.
* The [Standard constructor bindings][saved-ctor] need both exports,
  agreement on old heads and a shape matching each field map.
  The constructor equation comes from the layout at **all** argument
  tuples, so a constructor can also be partially applied. The checker
  runs without evaluating the bijections or the linked implementations.

The [Garden module][saved-example] has exactly the same text in both
developments. In its imports, `bud` and `fallen` have the same
expressions but different declared result types. Their sized
constructor applications use the original adapter's introduction
symbols. The ground link uses the published constructors.
`adapter_eq` proves agreement with the published source family.
`identifyAdapter?` checks the exact symbol and type arguments at the
incoming width vector and compares the widths pointwise with the plan.
Using only the published identities on the source fails this check.

```lem
open import Client
let plant (b : bool) = if b then bud true else fallen
let swap (b : bool) = if b then fallen else bud true
```

[Lean checks][saved-check] `bud` and `fallen`, then uses their certificates and
the conditional rule for both Garden definitions.
The [specialized reader][saved-obs] distinguishes their results on
every Boolean input by the earlier hit and miss theorems.
`garden_distinct` uses the two certificates to prove the same
distinction in the original link. `garden_false` refutes the Isabelle
function equation between the saved bodies in both interpretations.

Crossing the two same-typed bodies fails syntax comparison. So does
requesting an incorrect result site. With only the ordinary global
rules, both `Client.read` bodies load at their requested types but
translation declines. The next example supplies the missing rules.

### Check a saved pattern match

The [reader imported by Garden][indexed-example] contains this pattern.

```lem
val read : vine 2 bool -> bool
let read t = match t with | Rise (_, (Load (_, x) : knot 3 (bool * bool))) -> x | _ -> false end
```

The ground client uses `vine2` and `knot3`. In both links the Core
body tests a tag, selects a payload and uses ordinary product
projections. [Register][guard-example] the two total tag tests and
`snd` projections as global bindings. Register each payload selector
separately with `payloadBinding`, using the same field coordinates
as for its constructor. The [Standard rules][guard-std] derive the
tag law and the selector law on a hit from the installed layouts.
They compare the full nominal reference at the incoming widths, then
prove the widths agree with the site. The payload is Boolean for
zero fields, the field itself for one, and a right-associated product
for several. A tuple-valued field stays one field.

Pass `patterns.translate?` to `checkSavedWith?`. The
[guard checker][guard-translate] recognizes the exact conditional
from the two data libraries. In its true branch it records the test.
When `if p then q else false` is true it also records the facts
implied by both `p` and `q`. To use a selector, the destination test
must cover **the same tag and the entire translated argument** in
that binder context. [The proof][guard-view] transports the tag back
to the original argument and relates the selected fields on a hit.
It requires no agreement between default points on a miss.

The pattern compiler also retains an unreachable fallback such as
`if true then false else …`. Under an impossible Boolean condition
the checker still checks types and identities in that branch. Its
value cannot affect the result. Entering a lambda clears the branch
facts to avoid reusing a de Bruijn index for the wrong variable.
This conservative rule can reject a sound match.

The [reader certificate][guard-check] compares the two saved
functions on **every** corresponding tree. Its binding and the
certificates for `bud` and `fallen` then translate the actual
assertion bodies. `assertions` proves that `hit` holds and `miss`
fails in both expanded Isabelle models. The [negative controls][guard-no]
reject a missing inner guard and a selector applied to another
variable of the same type.

### Check a closed instance of a saved scheme

[Sprout][sprout] uses a type parameter in the carrier, the payload,
the default and the result.

```lem
open import Vine
val tip : forall 'a. 'a -> vine 2 'a
let tip x = Leaf x
val pick : forall 'a. 'a -> vine 2 'a -> 'a
let pick deflt t = match t with | Leaf x -> x | _ -> deflt end
assert got : pick false (tip true)
```

The specialized file changes only the two signatures.
[`checkInstance?`][instance-check] takes a qualified key, a complete
ordered list of closed type arguments and a result shape. It requires
a source `bodyAt` entry of the right arity and a monomorphic destination
at the same key. Lem's [`insertBody`][insert-body] substitutes the
arguments at every binder and global occurrence. The checker verifies
both resulting types, translates the instantiated source and compares
the exact destination syntax. `SavedInstance.eval_body` relates that
body to the published reference, even when a parameter is phantom.
`InstanceCertificate.binding` authorizes just this instance in a
subsequent check. [The example][instances] reuses both certificates
in the parsed assertion and rejects missing, extra and wrong arguments.
`got` proves the assertion in both expanded Isabelle interpretations
by computing the specialized Leaf branch and reflecting the result.

The [common program][client-isa] compares entire functions through
the carrier equivalence. `client_value` relates their Isabelle
interpretations. Two closed programs at the same coordinate can
feed [`Branch.specialization_iff`][guard-joint] to compare an equation
across the two runtimes. The [HOL4 comparison][guard-hol4] accepts
these same programs. Independent target models have separate
obligations for the symbols used by the equation. A successful
syntax check alone gives no agreement in such a model.
The checker does not evaluate the carrier maps, assume uniform
carriers, infer recursive equations or establish an implementation at
other type assignments. It can decline an opaque global identity or
a logically equivalent guard outside this syntax.

### Uniform matches above a closed recursive core

A finite list of types cannot cover all arguments of a polymorphic
scheme. In [Vine][uniform-links] every `Back` edge returns to the
same `list (vine 2 bool)`. Retain the generated `vine2` and `knot3`
for that cycle. Two ordinary declarations in `Layers` suffice for
all the remaining roots.

```lem
import Vine
type knot 'b = Load of 'b | Back of list Vine.vine2
type vine 'a = Leaf of 'a | Rise of ('a * knot (bool * 'a))
```

The original `Graft` client uses the following schemes and bodies.

```lem
open import Vine
val grow : forall 'a. 'a -> 'a -> vine 2 'a
let grow f x = Rise (f, Load (true, x))
val fetch : forall 'a. 'a -> vine 2 'a -> 'a
let fetch d t = match t with | Rise (_, (Load (_, x) : knot 3 (bool * 'a))) -> x | _ -> d end
```

`client_text` checks that changing the import to `Layers` and
spelling `vine 2` and `knot 3` as `vine` and `knot` accounts for
every changed client byte. Both complete batches link. The
[scheme lookup][uniform-graft] checks the two qualified symbols and
their types, including the different nominal tree heads.

The [source proof][uniform-source] reads the actual child assignment
from the indexed field. At width `w` the child has width `w + 1`
and pointed parameter `bool × α`. The list edge resets both arguments
independently of the parent. The [regular proof][uniform-layers]
checks the two separately allocated groups. In both developments the
constructor partition gives an [exact decomposition][uniform-layer]
into two alternatives. The existing ground bijection maps the reset
list element by element.

The [result][uniform-eq] has two scopes.

- `knotMap` and `vineMap` are bijections for **every** source width
  and corresponding regular instance, given an equivalence of the
  external parameter carriers. `guard_eq` and `match_eq` transport
  the nested test and result. `realize` chooses the original
  pointed parameter. For **every** indexed root it gives a
  bijection to the input type of the linked regular reader.
  `realize_fetch` verifies that reader against the source match
  at the given width. If the representation includes an
  explicit width as a pair, `tagged_image` restricts that carrier
  to pairs whose first component is the source width.
  `tagged_not_onto` exhibits the obstruction at the next width.
- `transport` and `fetch_eq` apply to the actual linked symbols
  at widths **2 and 3**, for every pointed type assignment. For
  the same assignment use the identity equivalence. A different
  assignment needs an explicit payload equivalence. The functions
  agree even on a `Leaf` or a `Rise` containing `Back xs`, where
  the result is `d`. The proof compares selectors only after their
  own tags succeed. `forall_fetch` ranges over every regular input.
  `equations` establishes the open deep equation
  `fetch d (grow f x) = x` in both linked Isabelle/HOL models.

```lean
module
import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Equivalence

open Silmaril.Logic.Lem ToIsabelle.Variant.Indexed.Uniform

example (δ : Core.TyEnv 1) (d : A δ) (t : src.Tree δ) :
    dst.fetch δ d (transport δ δ (.refl _) t) = src.fetch δ d t :=
  fetch_eq δ δ (.refl _) d t
```

This derivation uses the reset and the two unary alternatives. It
does not find a legal declaration for arbitrary nonregular groups.
The saved-body checker still specializes at closed types. Changing
the reader to `forall ''w 'a` and annotating its child with
`knot (''w + 1)` currently gives `unsupported expression in numeric
signature` in Standard. Pinned Lem reports that
`((1 + ''w) + (''a * -1)) = 0` is required by the definition but
not implied by the signature. The layout theorem for arbitrary
widths does not certify that rejected program.

### Native replay

The [driver][indexed-test] checks the rendered declaration, substitutes
the two client type spellings, copies Garden unchanged and specializes
the Sprout signatures. It also emits the two Graft clients and the
regular layers. It compares the bytes with the literals linked in Lean.
The [restricted renderer][ground-render] has no general text correctness
theorem.

[`Inspect.thy`][indexed-inspect] imports the generated `Garden.thy`,
`Client.thy`, `Sprout.thy`, `Graft.thy`, `Layers.thy` and `Vine.thy`
without edits. Isabelle2026 checks the nested case equation, the true claim
and the negation of the false claim, guarded selectors and the
higher-order equation.
It proves `read (plant b) = b`, `read (swap b) = (¬ b)` and
`plant b ≠ swap b`. For Sprout it proves `read (tip x) = False`,
`pick d (tip x) = x`, `pick d (Rise p) = d` and `pick False (tip True)`.

Graft uses the printer's distinct names `Leaf0`, `Rise0`, `Load0`
and `Back0`. Isabelle proves the polymorphic cases of `fetch`,
including both misses. At Boolean arguments it proves the two
round trips for each of `vine2` and `knot3`, and
`Graft.fetch False (lift_v t) = Client.read t`. Finally, the
pairs `(2, lift_v t)` comprise exactly the width-2 slice.
No pair tagged with 3 belongs to that image.

With both proof-skipping options disabled, the replay checks the
full propositions of 58 facts including native case and function
equations. It rejects oracles, hidden hypotheses, extra sort
hypotheses, premises and unresolved pairs. It proves the statements
in the inspection theory and leaves out the generated auxiliary files,
one of which requests a proof of the false claim.

Lean checks the particular parse and link, Core syntax, interpretation
and satisfaction. This gives no general correctness theorem for the
source language, the external printer, the Isabelle datatype package
or the ML readbacks. These certificates generate no Isabelle proof
script. The native replay checks the regular output independently.

[indexed-image]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Image.lean
[uniform-links]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Links.lean
[uniform-layer]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Thms.lean
[uniform-graft]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Graft.lean
[uniform-source]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Source.lean
[uniform-layers]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Layers.lean
[uniform-eq]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Equivalence.lean
[guard-example]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Guarded.lean
[guard-std]: ../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Guard.lean
[guard-translate]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Guard/Translate.lean
[guard-view]: ../../../Silmaril/Proofs/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Guard/View.lean
[guard-check]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Matches.lean
[guard-no]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Refusals.lean
[guard-joint]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Transfer.lean
[guard-hol4]: ../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Thms.lean
[sprout]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Sprout.lean
[instance-check]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Instance.lean
[insert-body]: ../../../Silmaril/Logic/Lem/Directives/Linker/Expression.lean
[instances]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Instances.lean
[saved-api]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Saved.lean
[saved-translate]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Translate.lean
[saved-law]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Thms.lean
[saved-bindings]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Bindings.lean
[saved-obs]: ../../../Silmaril/Proofs/Logic/Lem/ToIsabelle/Variant/Ground/Saved.lean
[saved-ctor]: ../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Saved.lean
[saved-example]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Saved.lean
[saved-check]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Certificate.lean
[client-api]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Thms.lean
[client-lib]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Library.lean
[client-names]: ../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Client.lean
[client-isa]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Client.lean
[client-programs]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Programs.lean
[client-readback]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Readback.lean
[ground-defs]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Defs.lean
[ground-check]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Check.lean
[ground-laws]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Thms.lean
[ground-render]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Render.lean
[ground-exports]: ../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Ground.lean
[ground-isa]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Thms.lean
[ground-example]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Example.lean

[indexed]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Thms.lean
[indexed-coordinates]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Thms.lean
[indexed-link]: ../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Thms.lean
[indexed-example]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Example.lean
[indexed-test]: ../../../tests/lem/isabelle_indexed/replay.sh
[indexed-upstream]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem#L54-L59
[indexed-package]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Tools/BNF/bnf_fp_def_sugar.ML
[indexed-inspect]: ../../../tests/lem/isabelle_indexed/Inspect.thy

[option-domain]: ../../../Silmaril/Logic/Isabelle/HOL/Native/Optional/Domain.lean
[optional]: ../../../Silmaril/Logic/Isabelle/HOL/Native/Optional/Thms.lean
[maybe-native]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maybe.lean
[map-native]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maps.lean
[parsed-maybe]: ../../../Silmaril/Logic/Lem/ToIsabelle/Maybe/Parsed.lean
[maybe-slices]: ../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Defs.lean
[collection-client]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Thms.lean
[option-test]: ../../../tests/isabelle/lem-options/OptionWitness.thy
[option]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Option.thy
[maps]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Map.thy
[maybe-lem]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem
[map-lem]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem
[the]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function_extra.lem#L38-L44
[description]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L1115-L1143

## Reproduce the checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Isabelle.HOL.Quotation.Thms +Silmaril.Logic.Lem.ToIsabelle.Audits'
lake env leanchecker --fresh Silmaril.Logic.Lem.ToIsabelle.Audits
```

For external corroboration use Lem at [3802cb04][bool] and Isabelle2026.
Save [the Boolean client](#a-parsed-boolean-proof) as `transport.lem`
in an empty directory, set `LEMLIB` to the absolute path of Lem's
library and run the following.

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
assertions and the client assertion. The [backend][backend] emits
auxiliary proof attempts. Disabling proof skipping alone does **not**
exclude oracles. See the [Basic_classes replay](#transfer-to-parsed-library-clients)
for an observed oracle and the [indexed replay](#native-replay) for
checks on full theorem statements and transitive dependencies. The Lean
derivation is independent of the printer, tactics and external kernel.

[hol]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOL.thy
[choice]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Hilbert_Choice.thy
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L275-L278
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3052-L3068
[checker]: ../../../Silmaril/Logic/Lem/Library/Boolean/Thms.lean
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem
[product]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/Product_Type.thy
[pairby]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/ocaml-lib/lem.ml#L6-L7
[tuple]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem
