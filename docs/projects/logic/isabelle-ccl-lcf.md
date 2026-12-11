# Isabelle/CCL and Isabelle/LCF

The [Isabelle2026 manual][manual] (preface, pp. 1–2) identifies both as
extensions of classical FOL and says they are undocumented. The rule
specifications below come from the theories in the [source release][release].
Names are relative to `Silmaril.Logic.Isabelle.Logics`.

| Logic | Public interface | Native interpretation | Worked proofs |
| --- | --- | --- | --- |
| Classical Computational Logic | [CCL.Thms][ccl] | Closed, untyped programs observed at weak head | [Parity, streams and coinduction][ce] |
| Logic for Computable Functions | [LCF.Thms][lcf] | Sorted terms interpreted by continuous maps on pointed ω-cpos | [Scott induction and guarded sums][le] |

A concrete difference is the left injection. In CCL, `inl(bot)` is the
canonical pair `〈true, bot〉`. In LCF, `INL(UU) = UU`. Both statements have
Pure proofs. [no_strict_embedding][comparison] shows why no injection on
program behaviors can identify the two left injections while preserving bottom
in both the payload and result domains.

On [recursive truth expressions][truth] the two interpretations agree.
The shared syntax has bottom, bits, conditionals and nested fixed points.
An expression expands to an executable CCL context and a sorted LCF term.
`Truth.value` evaluates each fixed-point body once at bottom. A defined
Boolean is maximal, and if the first iterate is bottom it is already
fixed. Leastness on each side justifies this algorithm.

* `result_iff` equates a defined LCF denotation with a Pure proof of the
  corresponding CCL evaluation. `divergence_iff` handles bottom.
* `order_sat_iff` and `equality_sat_iff` compare satisfaction in both
  unfolded institutions. One open LCF judgment corresponds to the closed
  CCL tests at **all** Boolean environments. The LCF environment map is
  surjective.
* [Examples][comparison] distinguish a recursive call in an unused branch
  from a call forced by the condition. The latter admits no evaluation
  proof at any result. The comparison is local to this fragment.

## How to use the objects

Each namespace exports `system`, `axioms : Isabelle.Axioms` and the unfolded
institution `inst := Isabelle.family.obj axioms`. Both systems extend
[Isabelle/FOL][fol] on **the same** scoped sequents and use `FOL.code`.
`inclusion` maps native proof trees, `fol_lt` proves strict inclusion of axiom
families, and `fromFOL` gives the induced institution comorphism. For
strictness, a Boolean FOL structure identifies all closed terms and makes all
relations true. This refutes a constructor distinction in CCL and a negative
order law in LCF. The same witnesses prove `fromFOL_not_isIso`.
`fromFOL_natural` proves that extending the native rule system and
translating to Pure commute, including on model reducts.

[Ground][ground] represents a rule instance by a curried Pure implication
between judgments. Local assumptions live inside a sequent. External
assumptions are whole sequents. A source law can itself have object
implications or quantifiers, with FOL rules for their introduction and
elimination. The two layers have separate meanings.

| Result in each namespace | Scope |
| --- | --- |
| `derives_iff` | Native finite-tree derivability iff Pure derivability at `Ground.signature`, with any list of external assumptions |
| `fromNative`, `modelExpansive` | Comorphism from the institution of rule-closed theories into the unfolded institution. Every native theory has an expansion |
| `fragmentIso` | Isomorphism on encoded judgments and canonical expansions of those theories |
| `locallySound`, `expand`, `sat_iff` | Each operational or domain interpretation validates every rule and expands to a model agreeing on every sequent |
| `sat_ufol_iff` | Agreement with the existing UFOL interpretation of the translated sequent in the corresponding first-order structure |
| `concreteIso` | Isomorphism restricted to the truth sets realized by concrete models and their canonical Pure expansions |

These comparisons leave arbitrary Pure formulas, other signatures and
noncanonical models outside the isomorphisms. In fact `not_iso_full`
rules out an isomorphism of the single-signature native institution with
the entire unfolded institution. The concrete completeness results below
have explicit restrictions.

## CCL

[Programs][programs] separate closed syntax, canonical weak-head values and
evaluation. A `Body` has slots for an environment and two arguments.
Lambda and case handlers introduce their own slots. Substitution crosses a
binder through its capture. The lambda handler of a case receives the reified
function and can apply it. A pair or lambda evaluates without forcing its
components or body. There is no inference rule from evaluation to object
equality. The meta-judgment uses a separate nullary predicate for each
syntactic program/result pair.

* `bot` and `fix` expand by self-application. `apply_iff` relates primitive
  application to the source case expansion. `fix_unfold` follows from beta
  reduction. `fix_le` proves that the result lies below every pre-fixed
  point of the executable body. Its proof adds a recursive call to the
  compatible relation and uses the shorter evaluation of the unfolded body.
  [eval?][evaluation] bounds derivation height. `eval_pure_iff`
  proves that some bound returns the given value iff Pure derives its
  evaluation. Exhausting one bound alone says nothing about divergence.
* `Below` compares observations by simulation. `Equiv` quantifies over
  two-sided bisimulations. Determinism yields `eq_iff`. A compatible
  relation closed under simulation on the right gives [Howe's
  congruence argument][howe]. In the function case it relates bodies applied
  to **related** arguments. [contextual_iff][context] proves approximation iff
  every unary context preserves termination from left to right. For the
  converse, case expressions distinguish heads, and projection and
  application test their components. `observational_iff` transfers the
  two-sided result to satisfaction of the Pure equality judgment.
* [Object termination][trm] uses the source definitions `Dvg(t) ≡ t = bot`
  and `Trm(t) ≡ ¬ Dvg(t)`. `Eval.object_eq` reconstructs a proof of
  equality to the result by induction on evaluation, using beta rules and
  FOL substitution in a subsystem without evaluator rules.
  `object_trm_iff` and `trm_iff` identify termination with provability of
  `Trm` in that subsystem and in Pure. Thus preservation of **provable**
  termination in all contexts characterizes order, and agreement
  characterizes equivalence. This does not establish completeness for
  arbitrary divergence or object equality.
* [Sets][sets] are sets of programs modulo bisimulation. Relations are sets
  of object pairs. `sim_shape` replaces existential head witnesses with
  projections and eta expansion. `gen_iff` includes the asymmetric bottom
  case for `POgen` and the symmetric case for `EQgen`.
  `PO_iff` and `EQ_iff` identify their greatest fixed points with the
  independently defined operational relations.
* The [rule instances][crules] include comprehension for predicate parameters,
  extensionality, the intersection/union definitions of least/greatest fixed
  points, induction and the three coinduction rules. The algebraic definitions
  apply to arbitrary maps. Tarski unfolding and strong coinduction require
  monotonicity. Complement on the nonempty program carrier refutes
  unconditional unfolding. The interpretations agree with Mathlib's
  `OrderHom.lfp` and `OrderHom.gfp` for monotone maps.
* [Finite coinduction][finite] uses singletons and unions. To prove the
  inclusion premise of `coinduct`, the proof introduces a fresh FOL
  variable, eliminates finite membership, generalizes, then discharges the
  closed hypotheses. `finite_eq` and `finite_po` turn a finite list of
  checked rows into Pure proofs. The stream example uses three rows.
  [Regular data][regular] may unfold infinitely, provided every state is
  explicit bottom, evaluates to a bit, or evaluates to a pair of states in
  the same finite graph. Restricting simulation to the graph gives a finite
  witness. `regular_order_iff` and `regular_equality_iff` prove exactly
  when the corresponding order and equality judgments are derivable.
  This completeness proof uses classical choice of the related pairs.

The program laws take closed arguments. The `Collection` rules allow open
membership tests, extensionality and set operations. Equality at a free
variable uses the coordinate for the intended sort. Least and greatest
fixed points and the closure in `coinduct3` have quantified membership
definitions. Sets have elements of sort `i` and comprehension uses named
predicate parameters. Abstraction
tests all closed program arguments, and set quantification ranges over the
powerset. Higher-type program fragments are represented by explicit contexts
and lambda programs. This covers the executable fragment of the source's
higher-order rule parameters. Canonical results are enforced by the `Value`
type, and substitution on syntax equality is Lean equality elimination.
The presentation omits general Pure higher-order unification and the
derived type and recursion libraries. Unary letrec uses a recursive lambda
program for the function parameter.

## LCF

[The language][language] has the source `tr`, `void`, products, sums, arrows
and type parameters. `Tm g a` consumes an environment of type `g` and
produces an `a`. Binding extends the environment by a product.
The [schemas][lrules] cover the order, functions, truth values, conditionals,
products, strict sums, void, induction and all eight admissibility rules.

* Every type parameter denotes a nonempty pointed ω-cpo. `tr` is
  `Part Bool`, `void` is `Part Empty`, and arrows are continuous function
  spaces. [StrictSum][sum] is the union of the two axes of a product.
  `when_continuous` proves joint continuity in both handlers and the input.
  The injection equations for `WHEN` require a non-bottom payload. Without
  that premise, a constant handler returning `TT` gives a counterexample.
* `adm` denotes [chain closure][scott]. The induction rule separately
  requires the bottom case and the step. In `adm_not_less` the upper bound
  is independent of the induction variable. In `adm_imp` it is the
  **negated** antecedent that must be admissible. The even finite naturals
  inside `ℕ∞` give a predicate that fails chain closure.
* `fixedPoint_iff` characterizes the existing [Kleene fixed point][kleene]
  on every pointed ω-cpo by the fixed-point equation and Scott induction.
  `least_FIX` gives its leastness. For the identity function every value
  solves the equation, while `FIX` selects bottom.
* [Derived leastness][least] uses Scott induction with the predicate
  `f(z) ≤ z → x ≤ z`. The admissibility proof uses `adm_not_less`,
  `adm_less` and `adm_imp`. The step uses monotonicity and transitivity.
  Keeping the bound inside the predicate lets FOL generalize the step in
  the empty context. `derives_least_prefixed`, `derives_least_FIX` and
  `derives_fix_identity` give Pure proofs for arbitrary well-typed terms.
  The additional `input_sub` and `sub_input` conversions express identity
  on either side of explicit environment substitution. They, like beta
  and eta, specify the representation of binding. They are separate from
  the axioms listed in `LCF.thy` and hold by reduction in every domain
  interpretation.
* [First-order lowering][lower] uses a carrier with one coordinate per sort.
  Every coordinate projection is onto. Terms return a value in its own
  coordinate with all others bottom. `eval_lower` and `holds_lower` prove
  preservation at every environment, including under both quantifiers.
  `holds_iff` compares the expanded Pure model with the domain interpretation.

## Quotations and checks

The optional [CCL][cq] and [LCF][lq] backends use Isabelle's shared inner
syntax and expand to ordinary Lean constructors. CCL accepts closed programs,
lambdas over `i`, application, `pair`, projections, `fix`, Booleans,
`bot`, conditionals and closed splices such as `‹t.embed›`. LCF takes an
environment type before the bar. Use `lcf_term%` for terms and `lcf%` for
formulas. Bound types include `tr`, `void`, `#n` and arrows. Use the
constructors for other binders and `adm`. The quotation APIs implement
selected forms of inner syntax. They do not parse or replay theory files.

```lean
module
import Silmaril.Logic.Isabelle.Logics.CCL.Examples
import Silmaril.Logic.Isabelle.Logics.LCF.Examples

open Silmaril.Logic.Isabelle.Logics
open scoped CCL.Quotation LCF.Quotation

example : CCL.eval? 8 ccl%[fst (fix (λx :: i. pair true x))] = some (.bit true) := rfl
example : LCF.Law lcf%[.void; f :: tr ⇒ tr := 0 | f (FIX f) = FIX f] :=
  LCF.Law.fix_eq (.par 0)
```

The quotation trees and CCL evaluator are executable. The FOL lowering
uses a classical injection for each countable symbol table. Its numbers,
and the binary ground codes of entire sequents, are proof representations
without a stable serialization contract. Some symbols carry suspended
syntax, including lambda bodies and admissibility predicates.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.CCL.Audits \
  +Silmaril.Logic.Isabelle.Logics.LCF.Audits \
  +Silmaril.Logic.Isabelle.Logics.Computational.Audits
```

## Sources

The SHA-256 digests identify the [manual][manual], [release archive][release]
and the original files under `Isabelle2026/src/` in that archive.

| Artifact | SHA-256 |
| --- | --- |
| logics.pdf | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
| Isabelle2026.tar.gz | `87941c6111a3a1bca585e3d8c68959882f2141c2baa3d33a699fc554f8008104` |
| CCL/Set.thy | `36cb1bd6328be213bd2e37c59ab4999fb8be04594c8ed3ffc462d2bc64729dcb` |
| CCL/Lfp.thy | `d65bbb97f96d4e3855de3519032b13b5b566b7dd84c981349680cf5c20e959c7` |
| CCL/Gfp.thy | `802932b1d72db6dca20d167d1c170f86cf6d375fd43477b4dc8c49f42063ad91` |
| CCL/CCL.thy | `bc78b8b71d41f9917cda82ffdf11b496c1634a5ea97893a8afd10c09b5c60092` |
| CCL/Term.thy | `2c4753dda8185bae7fe19f7ec41a9ee02a0a87c6e8d5827f4798327f77f7bcc1` |
| LCF/LCF.thy | `e447940c58aec6bea26ac7120c009cf5d2ac8f9471ec91b4980a20a056e9726e` |

[manual]: https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf
[release]: https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026.tar.gz
[ground]: isabelle-ground.md
[fol]: isabelle-fol-zf.md
[ccl]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Thms.lean
[lcf]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Thms.lean
[ce]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Examples.lean
[le]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Examples.lean
[comparison]: ../../../Silmaril/Logic/Isabelle/Logics/Computational/Comparison.lean
[truth]: ../../../Silmaril/Logic/Isabelle/Logics/Computational/Truth/Thms.lean
[trm]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Adequacy/Thms.lean
[finite]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Coinduction/Thms.lean
[regular]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Coinduction/Defs.lean
[least]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Induction/Thms.lean
[programs]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Programs/Defs.lean
[evaluation]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Evaluation/Defs.lean
[howe]: ../../../Silmaril/Proofs/Logic/Isabelle/Logics/CCL/Programs/Congruence.lean
[context]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Observation/Thms.lean
[sets]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Sets/Thms.lean
[crules]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/FirstOrder/Laws.lean
[language]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Language/Defs.lean
[lrules]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Language/Laws.lean
[sum]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Domains/Thms.lean
[scott]: ../../../Silmaril/Semantics/Domain/ScottInduction.lean
[kleene]: ../../../Silmaril/Semantics/Domain/Kleene.lean
[lower]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/FirstOrder/Thms.lean
[cq]: ../../../Silmaril/Logic/Isabelle/Logics/CCL/Quotation.lean
[lq]: ../../../Silmaril/Logic/Isabelle/Logics/LCF/Quotation.lean
