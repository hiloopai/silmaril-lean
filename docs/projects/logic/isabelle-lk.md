# Isabelle2026 LK and the LK0 sequent rules

`Silmaril.Logic.Isabelle.Logics.LK.axioms` is an object of the Isabelle axiom
lattice. `LK.inst` is its image under `Isabelle.family`. `LK0.axioms` and
`LK0.inst` give the foundation without the two extra rules in `LK.thy`.
`LK.lk0_lt` proves strict inclusion with a common judgment language and code.

## Entry points

| Import under `Silmaril.Logic.Isabelle.Logics` | Content |
| --- | --- |
| [LK0.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/Thms.lean) | Ordered propositional and structural rules for any formula type. This is the modal entry point. |
| [LK0.Syntax.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/Syntax/Thms.lean) | Scoped terms and formulas, descriptions, semantics, capture-avoiding substitution |
| [LK0.FirstOrder.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/FirstOrder/Thms.lean) | First-order and reflection rules, local and global readings of assumptions |
| [LK0.Presentation.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/Presentation/Thms.lean) | The LK0 objects and ground proof equivalence |
| [LK0.Derivations.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/Derivations/Thms.lean) | Gentzen closure, natural-deduction simulation and worked derivations |
| [LK0.Completeness.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK0/Completeness/Thms.lean) | Description-free first-order completeness and the external-premise counterexample |
| [LK.Completeness.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK/Completeness/Thms.lean) | LK0 conservativity and exact comparison with first-order proofs and validity |
| [LK.Description.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK/Description/Thms.lean) | Predicate-dependent descriptions, their observable institution and a countermodel |
| [LK.Thms](../../../Silmaril/Logic/Isabelle/Logics/LK/Thms.lean) | The LK objects, all native comparisons and the strict extension theorem |

## Writing sequents in Lean

Import [LK0.Quotation.Defs](../../../Silmaril/Logic/Isabelle/Logics/LK0/Quotation/Defs.lean)
and open the quotation scope. Both calculi use the same constructors. For example,
the following equations are definitional.

```lean
open Silmaril.Logic.Isabelle.Logics
open scoped LK0.Quotation

example {k} (a : LK0.Term k) :
    isa_lk_term%[k | THE x :: i. x = ‹a›] = .the (.eq (.var 0) a.shift) := rfl

example (g : List (LK0.Formula 0)) :
    isa_lk_seq%[0 | False, $g, False ⊢] =
      LK0.FirstOrder.seq [] (.bot :: (g ++ [.bot])) [] := rfl
```

`isa_lk%[k | …]` produces a formula. The binder declarations use sort `i`.
Splice a native term or formula with `‹…›` and a sequence with `$g`. The
shared grammar shifts each ambient splice once per enclosing binder. It also
handles `≠`, `if … then … else …` and nested descriptions. A sequent quotation
produces an object judgment with no local premises. Apply `LK.sentence` to
obtain its Pure encoding.

## What a judgment says

There are three separate contexts. A proof tree can assume entire judgments. Each
judgment has a finite parameter scope, **local** Pure premises and a goal. An object
sequent in a goal or premise has **two ordered lists**. A concrete sequence acts on
its tail by prefixing a list. This action is injective, and concatenation implements
function composition. `Holds` says that if every antecedent holds, some succedent
holds. An empty succedent expresses refutation.

* [LK0.Step](../../../Silmaril/Logic/Isabelle/Logics/LK0/Defs.lean) includes contraction,
  thinning and exchange of entire blocks on each side, shared-context cut, identity,
  false left, and both rules for each of negation, conjunction, disjunction and
  implication. Truth and equivalence expand by `True_def` and `iff_def`.
* [FirstOrder.Step](../../../Silmaril/Logic/Isabelle/Logics/LK0/FirstOrder/Defs.lean)
  adds both quantifiers, reflexivity and simultaneous substitution in all three
  context blocks. As in the release, `allL` and `exR` keep another copy of the
  quantified formula in the premise. For `allR`, `exL` and the uniqueness premise
  of `The`, variable zero is new. Every other block and local hypothesis is shifted.
  The rule for `THE` also needs a witness. `Expr.cond` expands the source definition
  of `If`. `Expr.interpret_cond` proves that it selects the intended branch.
* Equality and equivalence reflection require an empty object antecedent and a
  singleton succedent. They produce distinct term and formula equality judgments.
  The representation includes hypothesis, weakening, shifting, meta cut, conversion
  back to object equality or equivalence, description congruence, and sequent
  equality reflexivity, symmetry and transport.
* [LK.Step](../../../Silmaril/Logic/Isabelle/Logics/LK/Calculus/Defs.lean) adds
  `monotonic` and `left_cong`. A nested implication adds a local hypothesis to its
  subgoal and discharges it in the conclusion. Neither rule is imported by LK0 or
  the modal rule interface.

For example, take the external premise “if ⊢ P then ⊢ False.” LK derives P ⊢ False.
LK0 admits a second sound interpretation in which local hypotheses must hold at
every assignment in every structure of a chosen class. In the class of all
structures the premise holds because P can be false. The conclusion fails because
P can be true. This separates the two systems **with an external assumption**.
Without external judgments the two systems agree on all description-free end
sequents, including those with parameters.

## Comparisons

| Comparison | Proved scope |
| --- | --- |
| `derives_iff` in LK and LK0 | Native finite derivations with external judgment assumptions iff Pure proves the quoted judgment from the quoted assumptions |
| `fromNative`, `modelExpansive`, `fragmentIso` | Every rule-closed theory expands. The isomorphism restricts to encoded sentences and canonical representatives at the ground signature. |
| `firstOrderIso`, `sat_expand` | Realized truth sets of judgments over nonempty native structures correspond to their concrete expansions. |
| `LK0.Native`, `recover` | Injective UFOL embedding commuting with renaming and substitution. Exact UFOL syntax recovery. Description-free LK formulas translate back with equivalent truth. |
| `ufol_iff`, `nd_iff`, `fol_iff`, `UFOLImage.iso` | Native Tarski satisfaction in the corresponding expansion. The fixed-signature UFOL institution comparison uses structures up to elementary equivalence and only identity model morphisms. |
| `LK0.of_nd`, `LK.of_nd`, `of_fol` | Every native first-order natural-deduction proof transfers, including proofs with external assumptions. Isabelle/FOL transfers via its native translation. |
| `nd_derives_iff`, `nd_iff_pure`, `LK.fol_iff_pure` | Two-way proof agreement for **every** native UFOL end sequent at any scope, without external judgments. |
| `pure_iff_readSequent`, `LK.pure_iff_valid`, `LK.lk0_iff_pure` | For **all** description-free end sequents with empty local and external Pure contexts, LK and LK0 provability coincide with native first-order derivability and validity in every nonempty structure. |
| `Agreement.countermodel` | Independent finite case analysis for the closed Boolean fragment. |

The natural-deduction simulation uses all 13 rules of the
[existing checker](../../../Silmaril/Logic/Consequence/FirstOrder/Derivation/Defs.lean).
In particular, subset weakening is derived by block thinning, exchange and contraction.
Equality elimination uses a shifted fixed premise so substitution changes exactly the
intended occurrences.

## Why the first-order converse holds

1. The [native completeness theorem](../../../Silmaril/Logic/Consequence/FirstOrder/Completeness/Thms.lean)
   applies to any signature with a constant. The proof maps the finitely many
   symbols in the end sequent into a countable supply of fresh names. A
   consistent theory rejecting a universal can reject a fresh instance. The
   proof abstracts that constant throughout the tree and checks the shift
   under each binder. Saturation and the quotient of terms by proved equality
   give a nonempty countermodel. Signature maps transport proofs back.
2. LK0 proves both directions of the Boolean and quantifier expansions into
   the native basis. The readback uses the implication from the conjunction
   of the left list to the disjunction of the right list. An empty conjunction
   is true and an empty disjunction is false. LK0 derives the original sequent
   by assembling the left list and distributing the right list.
3. LK soundness and LK0 inclusion give the converse and conservativity.
   Intermediate proofs can use descriptions, reflection and, in LK, its two
   extra rules. Only the end sequent is required to be description-free.

The **object antecedent** is unrestricted. Arbitrary external judgments
change the comparison. `LK0.Native.shift_external` moves an assumed
nullary predicate from scope zero to scope one. `scope_obstruction` proves
that native ND cannot do this. Every ND rule premise has at least the scope
of its conclusion, so a positive-scope proof cannot use that leaf.

## Representation limits

The source constrains `THE` only on uniquely inhabited predicates.
`LK0.DescriptionModel` equips a UFOL structure with an arbitrary function from
predicates to individuals. `select` takes the unique witness when there is one,
and uses this function otherwise. `sound_descriptions` in both calculi checks
every rule with this interpretation. `LK.Description.iso` and `sat_expand`
identify its realized observations with their expansions into LK. Ordinary
syntax is independent of the function by `LK0.Native.interpret_eq_eval`.

The original UFOL expansion uses one fixed default per structure. Under that
choice, `(THE x. False) = (THE y. True)` holds in **every** structure. On a
singleton every two values coincide. On larger carriers neither predicate has
a unique witness, so the defaults coincide. An alternative Boolean model
uses the truth of the predicate at false as its fallback. The two descriptions
then differ. `Description.outside_fixed_image` and `Description.unprovable`
show why validity under fixed defaults cannot establish completeness for
arbitrary end sequents containing descriptions.

The source is polymorphic over types of class `term`. The concrete object uses the
[Isabelle/FOL signature](../../../Silmaril/Logic/Isabelle/Logics/FOL/Defs.lean)
with one nonempty individual sort and countably many operation and relation symbols
at each finite arity. Ordered blocks represent concrete list prefixes. The
[Ground encoding](../../../Silmaril/Logic/Isabelle/Logics/Ground/Thms.lean)
applies a typed predicate to an injective binary numeral for a whole judgment.
Its number expands by scope, hypotheses, goal, sides and tagged syntax. Pairing
can produce large numerals. Reflection is represented by explicit equality
judgments. The translation does not reimplement arbitrary Pure higher-order
unification, meta-equality rewriting, sort polymorphism or Isabelle tactics.
There is no unrestricted institution isomorphism or completeness claim for
end judgments containing descriptions or local Pure premises.

## Checks and release references

`all_ex` instantiates a universal and introduces an existential.
`equality_symmetry` uses substitution. `unique_description` establishes
`(THE x. x = a) ≡ a` by description introduction and reflection. A two-element
structure rejects the invalid generalization `∀x. x = a`. The
[Lean regressions](../../../Silmaril/Logic/Isabelle/Logics/LK/Examples.lean)
also check the transitive axioms of the main results.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.LK.Examples
lake build --wfail +Silmaril.Logic.Consequence.FirstOrder.Completeness.Examples
isabelle version
isabelle build -c -o quick_and_dirty=false -o skip_proofs=false -D tests/isabelle/lk
isabelle build_log -v LK_Examples
```

The [standalone theory](../../../tests/isabelle/lk/LK_Examples.thy) passed on
unmodified Isabelle2026 for Linux. `thm_oracles` listed no oracles for the four
examples. The [Isabelle2026 logics manual](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
describes LK in chapter 3, especially §§3.1 and 3.7. The theory files fix the
exact rule inventory and the boundary with modal logic.

| Release file | SHA-256 |
| --- | --- |
| [Sequents.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/Sequents.thy) | `17bcacc5345976eca5659f35e839cdc659489c4a58c3d087cded660fcae0204f` |
| [LK0.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/LK0.thy) | `56357c56231c0f16c3119527b0fcb00feafffea2ae896b56488fcc86a57cedd9` |
| [LK.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/LK.thy) | `d771fdd8aa048e1b890191c8fb4b2f1c6ded2ec65d16e24ab3ea3aed50a83966` |
| `logics.pdf` | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
