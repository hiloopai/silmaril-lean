# Isabelle first-order object logics

The [Isabelle2026 overview](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
refers to [Isabelle’s Logics, FOL and ZF](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics-ZF.pdf)
for the natural deduction systems in chapter 2 and set theory in chapter 3.

## First-order judgments

Import [IFOL.Thms](../../../Silmaril/Logic/Isabelle/Logics/IFOL/Thms.lean)
or [FOL.Thms](../../../Silmaril/Logic/Isabelle/Logics/FOL/Thms.lean).
All names below are relative to `Silmaril.Logic.Isabelle.Logics`.

* [Syntax and rules](../../../Silmaril/Logic/Isabelle/Logics/FOL/Defs.lean)
  implement the single individual sort fragment. Operation and predicate symbols
  are numbered separately at each arity. Terms and lifted substitutions come
  from UFOL. The object connectives are primitive except for defined negation
  and equivalence. This matters for intuitionistic implication and disjunction.
* `FOL.Seq` stores a scope `k`, local hypotheses and a goal.
  `system.derives Γ j` uses **whole sequents** from Γ as external leaves.
  Hypotheses inside a sequent are available for discharge. In `allI` the
  hypotheses are shifted past a fresh variable at index 0. In `exE` the result
  is shifted too. The witness cannot escape. `spec`, `exI` and equality
  substitution instantiate a formula using capture-avoiding substitution.
* `IFOL.toFOL` preserves every judgment and rule label. FOL adds exactly
  the source rule that concludes P from a subproof of P under ¬P.
* [FOL.code](../../../Silmaril/Logic/Isabelle/Logics/FOL/Coding/Thms.lean)
  distinguishes scopes, ordered contexts, arities and syntactic constructors.
  This injective numbering is intended for proofs. Its integers can be very large.

The source's `term` class is specialized to one sort. `Trueprop` is represented
by asserting an object sequent. The rules cover object conclusions. Pure
meta-equality reflection, Isabelle's parser, polymorphic type inference and
external proof replay are outside this fragment.

## Quote a first-order formula

The optional [FOL backend](../../../Silmaril/Logic/Isabelle/Logics/FOL/Quotation/Defs.lean)
uses the [shared Isabelle grammar and name resolver](isabelle-quotations.md#extend-the-notation).
`isa_fol%[k | …]` builds a native `FOL.Formula k` with `k` ambient
individual variables. Use `i` for the single individual sort. The
constructor types check scope and distinguish terms from formulas.
Import `FOL.Thms` or `IFOL.Thms` separately for the ground comparison.

```lean
module
import Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Defs
import Silmaril.Logic.Isabelle.Logics.IFOL.Thms

open Silmaril.Logic.Isabelle Silmaril.Logic.Isabelle.Logics
open scoped Silmaril.Logic.Isabelle.Logics.FOL.Quotation

def pointwise : FOL.Seq := ⟨0, [], isa_fol%[0 | ∀x :: i. ∃y :: i. x = y]⟩

example : (logic.{0} FOL.axioms).Derives Ground.signature ∅ (FOL.sentence pointwise) :=
  (Ground.derives_empty_iff FOL.system FOL.code pointwise).mp (IFOL.toFOL.derives IFOL.all_ex_eq)

def excludes {k} (t : FOL.Term k) (P : FOL.Formula k) : FOL.Formula k :=
  isa_fol%[k | ∀x :: i. ‹P› ⟶ x ≠ ‹t›]
```

The first proof takes `x` as the witness in IFOL, maps the tree into
FOL and applies the ground derivability equivalence. The
[worked comparison](../../../Silmaril/Logic/Isabelle/Logics/FOL/Quotation/Examples.lean)
shows that `∃y :: i. ∀x :: i. y = x` is unprovable without premises.
Its encoding holds in `FOL.expandUFOL N` exactly when the nonempty
carrier of `N` has one element.

The fragment accepts typed groups, parentheses, `∀`, `∃`, `=`, `≠`,
`True`, `False`, `¬`, `∧`, `∨`, `⟶` and `⟷`. Equivalence expands
to both implications conjoined, as in [IFOL.thy](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/FOL/IFOL.thy).
Splice native terms or formulas, including applications and predicates,
with `‹…›`. Each intervening binder shifts the splice. A variable name
refers to its nearest binder. HOL types, lambdas, application syntax,
conditionals and Pure propositions are rejected. Build the checks with
`lake build --wfail +Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Examples`.

## Ordinary first-order semantics

[The comparison](../../../Silmaril/Logic/Isabelle/Logics/FOL/Semantics/Thms.lean)
uses every nonempty UFOL structure over `FOL.signature`. `FOL.models` is a
bijection of structure records in the base universe. The direct interpretation
also accepts larger carriers. `holds_toUFOL` and `holds_ofUFOL` give both
satisfaction laws at every assignment. Consequently both round trips yield
semantically equivalent formulas. The laws concern classical truth.
`validIn_toUFOL` covers open natural deduction judgments, and `sat_iff`
specializes the comparison to UFOL institution sentences.

`locallySound` checks every rule against the universally closed local
implication. `sound` lifts the result to trees when their external leaves
hold. For example, `IFOL.all_ex_eq` proves ∀x ∃y. x = y by reflexivity,
existential introduction and universal introduction. `IFOL.not_ex_all_eq`
uses a two-element structure to refute ∃y ∀x. y = x even in classical FOL.

## Comparison of proof systems

Import [FOL.Comparison.Thms](../../../Silmaril/Logic/Isabelle/Logics/FOL/Comparison/Thms.lean)
for a conservative embedding of the existing
[ordinary natural deduction calculus](../../../Silmaril/Logic/Consequence/FirstOrder/Derivation/Defs.lean).
Both translations commute with substitution. The translation back to
UFOL recognizes the source definitions of truth and negation. Thus
`to_ofUFOL` and `seq_to_ofUFOL` are literal syntactic equalities.

* `ofUFOL_derives` simulates every ordinary rule by object rules.
* `toUFOL_derives` simulates every FOL rule by ordinary rules. For
  existential elimination, the translated minor premise gives ¬P under
  the shifted context and shifted ¬R by contraposition. Universal
  introduction contradicts the translated existential ¬∀¬P.
  Double negation elimination then gives R.
* `derives_ofUFOL_iff` and `nd_pure_iff` give proof equivalence for
  **every** ordinary open or closed sequent, with arbitrary external ordinary
  sequent assumptions. `sat_expand_nd` gives the corresponding model law.
  The embedding preserves provability, without identifying proof trees.
  The opposite syntax round trip can expand primitive FOL connectives.

The [two-world countermodel](../../../Silmaril/Logic/Isabelle/Logics/IFOL/Kripke/Thms.lean)
has one individual and predicates true only at the upper world.
Implication quantifies over accessible worlds. Persistence lets universal
quantification over the singleton reduce to its body. Substitutions leave
forcing unchanged. Every IFOL rule preserves local validity at both worlds.
At the lower world a nullary predicate P is false but ¬¬P holds. FOL proves
the corresponding sequent by modus ponens, falsity elimination and its
classical rule. `IFOL.axioms_lt_fol` therefore gives strict inclusion,
with different derivability on the same syntax. This frame suffices to
separate the systems. No general Kripke completeness result is used.

## Unfolding into Isabelle/Pure

`IFOL`, `FOL` and [ZF](../../../Silmaril/Logic/Isabelle/Logics/ZF/Thms.lean)
each expose `axioms : Isabelle.Axioms`, `inst := Isabelle.family.obj axioms`,
`fromNative`, `fragmentIso` and `derives_iff`. They use
[Ground](../../../Silmaril/Logic/Isabelle/Logics/Ground/Thms.lean) with
the same quotation `FOL.sentence j`. A rule instance is a curried Pure
implication between typed applications of the judgment predicate to binary
numerals. `IFOL.inclusion` and `ZF.inclusion` are the images of raw axiom
inclusions under the Isabelle functor.

There are two different comparisons.

1. At `Ground.signature`, native tree derivability from any list of external
   sequents is equivalent to derivability of their quotations in the embedded
   Pure calculus. The native institution in `fromNative` uses deductively
   closed sets of judgments. `fragmentIso` is a two-sided isomorphism with
   their canonical expansions and the image sentences.
2. `FOL.sat_expandUFOL` computes truth in the expansion of **each actual
   UFOL structure** by ordinary natural deduction validity.
   `FOL.ufolIso` compares the one-signature institutions of realized truth
   sets and their canonical Pure expansions. Models agreeing on every
   represented judgment give the same truth set. This forgets structure
   homomorphisms and the rest of the signature category. These results do
   not assert completeness for Tarski models or an isomorphism with all
   models of the unfolded institution.

## ZF

The [schemes](../../../Silmaril/Logic/Isabelle/Logics/ZF/Defs.lean) represent
extension, union, power, infinity, foundation and replacement from
`ZF_Base`. The binary predicate 0 is membership. Operation symbols 0 and 1
of arity zero denote the empty and infinite sets. Unary operations 2 and 3
are power and union. The source defines unordered pairing by replacement
over Pow(Pow(0)) and successor by pairing and union. `upair` and `succ`
expand those definitions. `uniquePart` asks that a candidate output satisfy
the predicate and every satisfying output equal it. This expresses the
source's restriction to inputs with a unique output.

For `P : FOL.Formula (l + 2)`, index 0 is the output, 1 the input, and the
remaining indices are free parameters. `primReplace A P σ` takes A and all
l parameter terms as arguments. `functional` demands **at most one** output
on A. This is a premise of the inference, so a proof may use the current
local context to establish it. `holds_functional` proves the exact predicate
interpretation, including simultaneous substitution under the three binders.
The family ranges over finite formulas, including nested replacement
applications. It does not quantify over arbitrary Pure functions in the
object language.

### Why the model construction terminates

The [operation number](../../../Silmaril/Logic/Isabelle/Logics/ZF/Expansion/Thms.lean)
is injective for a fixed parameter count and strictly greater than every
operation number in P. Arity records the count. Stage n assigns the
interpretations of symbols below n. The interpretation assigned to P's
operation uses the earlier stage to interpret P. `eval_primReplace` proves
the resulting operation uses exactly the truth of P in the final model.
Its input set and parameters may themselves be arbitrary terms.

### Relationship to native set theory

The repository's independent
[set.mm semantics](../../../Silmaril/Logic/SetTheory/Axioms.lean) and
[scoped membership calculus](../../../Silmaril/Logic/SetTheory/Inductive/ZF.lean)
are the comparison targets.

* `algebra_nonempty` constructs the operations from a nonempty membership
  structure satisfying `SetTheory.ZF M (Fin 4)`. This is the **semantic**
  version of the schemes, which permits arbitrary valuation predicates.
  Separation sharpens the native power and union bounds to iff laws.
  Restricting a relation to the input set makes native replacement applicable
  to partial functions. The native `inf2` supplies the inductive set.
* `mem_upair` and `mem_succ` prove the exact membership laws needed for
  infinity. `locallySound` verifies every inference in the resulting model.
* `NativeModel` uses the hypotheses of `SetTheory.Inductive.ZF.sound` at
  all finite scopes. `standard` supplies a concrete witness on Mathlib's
  `ZFSet`. `holds_translate` compares every scoped membership formula at
  each valuation. `sat_expand` gives an iff on local sequents in the Pure
  model. `sat_of_setTheory` carries native ZF derivations to truth in every
  such expansion. `setTheoryIso` specializes the observational institution
  isomorphism to native model expansions.

The named operations are chosen noncomputably. The schemes leave the value
of nonfunctional replacement unspecified. No choice axiom is added to
the object logic. The results do not establish mutual simulation of the
two different ZF proof calculi or completeness for membership structures.

[Worked proofs](../../../Silmaril/Logic/Isabelle/Logics/ZF/Examples.lean)
derive that Inf is inhabited and discharge the functionality premise to
obtain the conditional replacement law. A one-element structure with empty
membership refutes the first sequent in FOL, proving `fol_lt_axioms`.
For the predicate y = y on Inf, omitting functionality would imply that
the resulting set contains itself. `not_unguarded` refutes that instance
using the standard model.

### Converse for semantic schemes

[ZF.Reduct.Thms](../../../Silmaril/Logic/Isabelle/Logics/ZF/Reduct/Thms.lean)
characterizes the nonempty membership structures that admit the named
operations and their laws in
[Algebra](../../../Silmaril/Logic/Isabelle/Logics/ZF/Algebra/Defs.lean).
`algebra_iff` and `algebra_iff_all` give equivalence with native semantic ZF
on four variables and on all finite scopes respectively. In fact
`Algebra.toSetTheory` allows any variable type with decidable equality.
Both sides of this characterization use **arbitrary predicates**. The
finite object formulas alone are a narrower class of instances.

In the converse proof, replacement yields separation. Foundation identifies
the empty image with zero and rules out self-membership via singletons.
The native infinity axiom `ax-inf` accepts an arbitrary starting set a.
`Algebra.exists_inf` collects the successive von Neumann successors of a,
indexed by the successive successors of zero inside Inf. Irreflexivity
makes the index sequence injective. The proof uses semantic replacement
on a relation quantified over the external natural numbers.

There is also a [tree proof](../../../Silmaril/Logic/Isabelle/Logics/ZF/EmptySet.lean)
using just the represented **syntactic** rules. The predicate False is
functional, so its image has no members. Foundation and disjunction
elimination identify the image with 0. Equality substitution and existential
introduction prove the translation of the independent native statement
`SetTheory.Inductive.ZF.emptySet`. This is an example of a common theorem
with different proofs in the two calculi.

## Structural quotations

[ZF.Quotation.Thms](../../../Silmaril/Logic/Isabelle/Logics/ZF/Quotation/Thms.lean)
contains checked examples. ZF extends the
[first-order backend](#quote-a-first-order-formula) with named applications.
It recognizes membership, 0, Inf, Pow, Union, Upair, succ and Subset.
Build parameterized replacement with `ZF.primReplace` and splice it as
a term. For a Pure quotation, pass the local sequent to `FOL.sentence`.

```lean
import Silmaril.Logic.Isabelle.Logics.ZF.Quotation.Thms

open Silmaril.Logic.Isabelle.Logics
open scoped FOL.Quotation ZF.Quotation

example {k} (t : FOL.Term k) :
    isa_fol%[k | ∀ x :: i. x = ‹t›] = .all (.eq (.var 0) t.shift) := rfl

example : ZF.system.derives [] ⟨0, [], isa_zf%[0 | ∀ x :: i. ¬ (x ∈ 0)]⟩ :=
  ZF.no_mem_zero
```

## Release sources and verification

| Isabelle2026 source | SHA-256 |
|---|---|
| [IFOL.thy](https://isabelle.in.tum.de/repos/isabelle/raw-file/Isabelle2026/src/FOL/IFOL.thy), lines 28–103 | `8a2738c1dacac2116e0a167a67358a67158225174205fca1ba4deffec623773f` |
| [FOL.thy](https://isabelle.in.tum.de/repos/isabelle/raw-file/Isabelle2026/src/FOL/FOL.thy), lines 18–27 | `0885d0a674807a8d77a8321ac4078f4428a6107bc76b57d8110a9a317871b633` |
| [ZF_Base.thy](https://isabelle.in.tum.de/repos/isabelle/raw-file/Isabelle2026/src/ZF/ZF_Base.thy), lines 19–162 | `33693f4e5d03933f2a0d36ed8350c3e541286cee9889e48f9e39eff5a1e63401` |

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.ZF.Audits
```
