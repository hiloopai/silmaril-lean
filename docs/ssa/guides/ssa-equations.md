# Equations for Neel Krishnaswami’s calculi

**Neel Krishnaswami** developed the calculi, translations and semantics in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The institution construction and proofs described here are new Silmaril work.
They make explicit what it means to interpret a typed equation under a change
of vocabulary. They make no corrections to Krishnaswami’s definitions.

## Typed equations with a local vocabulary

Import [Thms](../../../Silmaril/SSA/CalculusInstitution/Thms.lean).
Names below are in `Silmaril.SSA.CalculusInstitution`.

* `Language` gives the judgment and terms at each signature. An `Equation`
  has one judgment and two terms. In a calculus with binders the judgment
  can include the whole typing context.
* A `Sentence L S` consists of a local signature `X`, a map `X ⟶ S` and a
  native equation over `X`. Use `Equation.native` for the identity map.
  `Sentence.map` postcomposes the map. The local syntax stays intact.
  `Sentence.map_native` says every sentence is obtained this way.
* `Semantics` takes a contravariant functor to categories of models and a
  typed evaluator. `room` reduces the model along the sentence's map and
  compares the two denotations. `sat_native`, `satisfaction` and
  `unique_extension` show that this is the unique satisfaction predicate
  extending native equality and satisfying the institution law. `inst`
  bundles the result. Reducts act on morphisms as well as objects.
* `Semantics.comorphism` lifts local equation translations compatible with a
  natural translation of models. `entails_iff` reflects and preserves
  semantic consequence for signature inclusions with a retraction.

Explicit maps cost an extra universe when signatures are large. Different
local presentations of the same equation remain distinct sentences. The
generic construction requires neither a renamer for raw syntax nor an
equational completeness assumption.

## Signatures and judgments

[Signature](../../../Silmaril/SSA/CalculusInstitution/Signature.lean) uses
Krishnaswami's `SSA.Sig` from `lean/SSA/Iter/Syntax.lean` directly.
`SigMap S T` sends each base sort to an arbitrary data type over `T`.
`substTy` extends this assignment through unit, zero, binary products
and sums. Pure and effectful instructions map separately, with equalities
for both endpoints of each profile. There is no injectivity requirement.
`substTy_id` and `substTy_comp` prove the substitution laws by induction.
`SigMap.signatureCategory` uses them for the category laws. Maps compose
in diagram order. They preserve the binary tree of constructors around
substituted sorts. No padding or reassociation is implicit.

[Syntax](../../../Silmaril/SSA/CalculusInstitution/Syntax.lean) packages
the judgments of `lean/SSA/{Iter,Lab,EEC}/Syntax.lean` without converting
terms to a second syntax. Use `direct ε`, `labels`, `Enriched.values` and
`Enriched.computations`. A label equation includes the stoup and the
label or region result. An EEC† computation has an optional stoup.
All four languages accept `Equation.native` and `Sentence.map`.

## Native institutions

[Native](../../../Silmaril/SSA/CalculusInstitution/Native.lean) exports the
calculus instances. Each `Semantics` has a room functor `.institution` and
a bundled institution `.inst`. The smaller imports below expose individual
constructions. Source paths in the table are relative to `lean/SSA/` at
the revision above. The [source notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the permission and the Lean tree hash.

| Equation language | Native terms | Evaluator or translation | Source |
| --- | --- | --- | --- |
| `direct ε` | `Tm` | `Freyd.iter ε` uses `Interp.interp`, including parameterized iteration | `Iter/Sem`, `Cat/IndexedFreyd` |
| `direct .pure` | `Tm` | `Freyd.pure` uses `interpP` in the value category | `Iter/SemSubst` |
| `labels` | `LTm` | `Freyd.lab` uses `interpL` for both labels and regions, including `fix` | `Lab/Sem` |
| `regions` | `Rgn` | `Freyd.lexical` uses `Rgn.tr` | `Lex/Syntax`, `Lex/Sem` |
| `anf`, `strict` | `Ord.ARgn`, `Ord.SRgn` | `Freyd.anfRegion`, `Freyd.strictRegion` use the underlying regions | `Ord/Strict` |
| `ordinary` | `Ord.WfProg` | `Freyd.program` uses the supplied rooted dominance derivation and `Der.reg` | `Ord/Dominance`, `Ord/Reg` |
| `Enriched.values`, `Enriched.computations` | `EEC.Val`, `EEC.Cmp` | `Enriched.allVal`, `Enriched.allCmp` evaluate in enriched Elgot models | `EEC/Sem`, `Cat/Elgot` |

Each [Freyd fragment](../../../Silmaril/SSA/CalculusInstitution/Freyd.lean)
offers three choices of discrete model categories.

* `.categorical` includes every indexed Elgot Freyd category in the specified
  universes and every interpretation in it.
* `.inFamily b` uses all interpretations in a chosen family of backgrounds.
* `.monadic` uses every strong Elgot monad over a distributive value
  category in the specified universes. `monadic_loop` exhibits the bind
  and parameterized dagger from `Cat/MonadFreyd` at an actual loop.
  `Freyd.Fragment.kleisli` and `entails_monadic` transfer consequence to
  these models.

The EEC† models also form discrete categories. These choices leave the
internal morphisms and operations of each semantic category intact.
`Freyd.restrict` and `Enriched.restrict` evaluate sort
images and transport instructions along equality of their interpreted
profiles. Reduct fixes the background. In EEC† it transports the direct
and label effects separately. Both `restrict_comp` theorems prove equality
of the entire resulting interpretation.

## Isomorphisms between interpretations

Fix one distributive value category `V`. To retain changes of effect
representation as model morphisms, use a Freyd fragment's
`.categoricalIsos V`, `.monadicIsos V` or `.withIsos K`. Here `K` is a
family of indexed Elgot Freyd categories on `V`.

* [ModelIso](../../../Silmaril/SSA/CalculusInstitution/ModelIso.lean)
  uses Krishnaswami's `IndexedFreyd.Equiv` from `Cat/IndexedFreyd`.
  A `Freyd.ModelIso I J` retains the bijection at each input and
  result, preserves parameterized iteration and takes `I` to `J`
  by `Interp.map` from `Model/Transport`. Identity, composition and
  inversion give a groupoid. Such arrows fix the base sorts and pure
  instructions. Effectful instructions are transported by the bijection.
* [ModelReduct](../../../Silmaril/SSA/CalculusInstitution/ModelReduct.lean)
  proves `Freyd.map_restrict` by commuting profile casts with the
  bijection. `reduct_comp` compares entire functors. `groupoids` acts
  on both interpretations and their isomorphisms. Each reduct is faithful.
  `Fragment.toDiscrete`
  keeps the sentences and includes the discrete models in the groupoid.
  `entails_discrete_iff` proves that the two choices give identical
  consequence with premises for the same family.
* `Fragment.kleisliIsos` compares the categorical and monadic choices.
  `inclusionFullyFaithful` gives an inverse on each set of morphisms.
  Monads are indexed by `ULift` to align the universes. The comparison
  uses isomorphisms of their induced Freyd representations. It assumes
  no reconstruction or equivalence of classes of models.
* [ModelTransport](../../../Silmaril/SSA/CalculusInstitution/ModelTransport.lean)
  uses Krishnaswami's transport theorems to prove satisfaction invariant
  under these morphisms. See `ModelIso.sat_iter`, `sat_pure`, `sat_lab`,
  `sat_region`, `sat_anf`, `sat_strict` and `sat_program`.
  `CIsos`, `DIsos` and `lowerIsos` retain the model morphisms during
  translation. `iterClassicIsos`, `pureClassicIsos` and
  `labClassicIsos` support the ambient equation presentation below.

`Examples.relToPowerset` uses Krishnaswami's `TypeModel.relEquiv`
from `Model/RelMonad` as an arrow between interpretations over types.
`different_models` proves that the two objects are distinct.
In `reduct_not_full`, identifying two constants makes a model and its
reduct agree after another restriction. There is no isomorphism between
them before that restriction because they disagree on a pure equation.
The groupoid has no arrows changing the value category or using a
noninvertible effect map.

## Equations in the ambient signature

[EquationAction](../../../Silmaril/SSA/CalculusInstitution/EquationAction.lean)
works over any signature category. Supply an `Action` that maps whole
equations and satisfies identity and composition. Given agreement of
inlining with reduct, `Action.classic` has **equations themselves** as
sentences. Its model functor is unchanged. `Action.classic_entails_iff`
allows arbitrary linked premises and conclusion to be replaced by their
inlined equations. `Action.inst` lifts these equations with `ULift` so
that `Action.comorphism` can compare institutions in the same universe.

`Action.inline_native` makes identity-link quotation a right inverse of
inlining. `inline_map` proves naturality under arbitrary signature maps.
At each signature, `quotientEquiv` identifies the quotient of linked
sentences by **identical inlined equations** with the ambient equations.
Equality here includes the judgment and both ordered terms. It makes no
appeal to provability or semantic equivalence.

[Action](../../../Silmaril/SSA/CalculusInstitution/Action.lean) proves
`SigMap.tm_id`, `tm_comp`, `ltm_id` and `ltm_comp` by induction on
Krishnaswami's `Tm` and `LTm`. Contexts, stoups and instruction profiles
can change. The term laws use heterogeneous equality. Packaging the
judgment with the terms gives ordinary equality in `equation_id`,
`equation_comp`, `labelEquation_id` and `labelEquation_comp`.

[Inlined](../../../Silmaril/SSA/CalculusInstitution/Inlined.lean) provides
`iterAction ε` and `labAction`. Use `Inlined.iterClassic b ε`,
`Inlined.pureClassic b` or `Inlined.labClassic b` for small sentences.
Choose `b = id` for categorical models or `b = MonadWorld.world` for
monadic models. The corresponding bundled institutions are `Inlined.iter`,
`pure` and `lab`. `Inlined.inlineIter`, `inlinePure` and `inlineLab`
are the comorphisms from the linked presentations.

`Inlined.inlineRegion` and `inlineProgram` compose lowering locally with
inlining in the ambient label vocabulary. `Inlined.sat_program` and
`entails_program` compare ordinary SSA with these label equations, even
with premises. This uses the supplied dominance evidence without having
to rename it. It does not give a substitution operation on raw programs.

## Ordered presentations

The optional [Presented](../../../Silmaril/SSA/CalculusInstitution/Presented.lean)
header combines an equation action `Q` with an existing split term
presentation `P`. `Q.present P` expands a whole equation, applies
the signature map, then quotes the result. `Action.map_eq_iff` shows
this is the unique image with the required expansion. `expand_inline`
and `presentedIso` compare the ordered and expanded ambient equations,
naturally in signature maps. The isomorphism fixes the model category.

Import [IndexedAmbient](../../../Silmaril/SSA/CalculusInstitution/IndexedAmbient.lean)
for [ordered calculi](ssa-indexed-krishnaswami.md) and
[SSA programs](ssa-indexed-regions.md). It reuses their profiles, term
classes and compiler. The common ordered family is indexed by `Fin n`.
Product and sum types at zero are unit and zero. At one the type is
unchanged. From two onward the fold associates to the right without
padding. No theorem here changes the padded SSA exit record.

* `IndexedAmbient.iter`, `pure` and `lab` take a dialect and a family
  of backgrounds. `ambient` and `expansionIso` work with any compatible
  semantics. `entails_inline` compares consequence with the linked
  institution of `SSA.Indexed`.
* `compile` translates a linked indexed program equation into an
  equation on ambient control classes. `expand_compile` gives its exact
  binary image. `compile_map` proves that profile change commutes with
  compilation. `sat_compile` and `entails_compile` allow arbitrary
  links and premises. `sat_compile_iso` also allows an isomorphism
  between the model testing the program and the one testing the controls.
  `compileIsos` bundles this translation as an institution comorphism
  over the raw profiles. It retains all arrows of the model groupoids.

Term classes here identify identical expansions. A separate quotient,
`Action.quotientEquiv`, can identify linked sentences with identical
inlined equations. Neither quotient identifies operands merely because
they agree in every model. No action on the original mixed spellings
or the coarser graph quotient is required.

## Translation and provability

* [Inlining](../../../Silmaril/SSA/CalculusInstitution/InlineThms.lean)
  substitutes types and instructions structurally. `SigMap.interp_tm`,
  `interp_pure` and `interp_ltm` prove agreement with reduct in every
  indexed Elgot Freyd interpretation. The two context objects are equal
  propositionally, so the proofs compare arrows by heterogeneous equality.
  The induction uses Krishnaswami's `Cat/HEqCongr` and follows his
  `Model/Transport` congruence method.
* [Provability](../../../Silmaril/SSA/CalculusInstitution/Provability.lean)
  uses the term model from `Complete/Complete`. `Freyd.iter_linked_iff`
  and `lab_linked_iff` characterize validity in all small categorical
  models by derivability of the **target** equation. `map_eqv` and
  `map_leqv` transport derivability along arbitrary `SigMap`s.
  `lexical_linked_iff` and `ordinary_linked_iff` lower to λ_lab before
  inlining. These equivalences concern validity without premises.
* [C and D](../../../Silmaril/SSA/CalculusInstitution/Translations.lean)
  use `Trans/Denot`. `Freyd.entails_C` and `entails_D` preserve and
  reflect consequence with premises for any family. C uses the dispatch
  continuation. D extends the input context for a label. `subsumption`
  embeds pure computations into impure ones. `pure_implies_iter` starts
  with equality in the value category, which can be stronger.
* [SSA](../../../Silmaril/SSA/CalculusInstitution/Ordinary.lean) uses the
  exit record of `Lab/Record` as given, including its terminal tail.
  No identification with an unpadded finite fold is assumed.
  `Lowering.entails_iff` covers inherited equations through
  `regionToLabel`, `programToRegion`, `strictToRegion` and `anfToRegion`.
  `Freyd.normalize`, `nest` and `eraseStrict` compare lexical, strict
  and ordinary SSA. Erasure uses choice (`Ord/Erase`, R4).
  `dominance` requires reachability of every selected block (`Ord/R3`).
  `reorder` uses the exact blocks of `Ord/Reorder`.
* [Enriched models](../../../Silmaril/SSA/CalculusInstitution/Fragments.lean)
  use `EEC/DualSem` and `Trans/Fragments`. `Enriched.dualValue` and
  `dualComputation` use an involutive model map. `embedPure`, `embedDirect`
  and `embedLabel` translate equations to EEC†. `label_iff` uses
  injectivity of the Kleisli forms for **full** computation equality.
  `value_sound` and `computation_sound` validate the uniformity rules
  with `Side.pure` from `EEC/Purity`.
* [Monadic EEC†](../../../Silmaril/SSA/CalculusInstitution/SetFragments.lean)
  uses `Model/KleisliModel` and `Model/KleisliFragments` over types.
  `Enriched.monadicVal` and `monadicCmp` allow two independent effects.
  `expand` builds a common interpretation from a single Kleisli operation
  per instruction. `expand_direct` and `expand_label` recover the input
  exactly. `setDirect_expansive` and `setLabel_expansive` therefore let
  `Corridor.entails_map_iff` reflect consequence for the corresponding
  Set-based classes.

[Examples](../../../Silmaril/SSA/CalculusInstitution/Examples.lean) gives
a signature map identifying two pure constants. `separated`, `identified`
and `no_expansion` show why reflection fails in general. `diverges` uses
`Model/Rel` and `Model/RelMonad` to separate an infinite loop from a
return in the powerset monad.

The native instances compare entire denotations. They do not assert
completeness for EEC†, the pure value theory, or monadic models alone.
The linked sentence type retains distinct local presentations.
The EEC† signature action uses explicit maps.
Concurrency, assertions and program refinement require other judgments.

## Diagram models

[Diagram](../../../Silmaril/SSA/CalculusInstitution/Diagram.lean) uses
categories as signatures, functors as models and natural transformations
as model morphisms. A signature functor precomposes each model.
`Diagram.inline` applies it directly to both parallel arrows.
`sat_inline` compares this with reduct semantics. `Diagram.action` and
`Diagram.inlined` give the ambient equation presentation. `valid_self_iff` uses the
identity model to separate unequal arrows. `preserves` and `reflects`
explain the roles of epic and monic components of diagram morphisms.

`Diagram.monadic T` takes diagrams in Mathlib's Kleisli category.
`kleisliComorphism` goes from base-category equations to Kleisli equations.
Its model map goes back by postcomposition with the Kleisli right adjoint.
`recover` precomposes the extension of an arrow with the unit to recover
the arrow, proving faithfulness for any monad. Diagram models alone place
no iteration laws on a monad.

## Sources and checks

Krishnaswami's `notes/proofs.md` §§1, 3 and 8 and `notes/ssa.md` §§2–4
motivate the use of typed parallel terms, categorical interpretations and
Kleisli semantics. His `notes/lambda-iter-and-eec.md` draws on
J.-E. Ghalayini's *Categorical Imperative Programming*,
[Ghalayini and Krishnaswami](https://arxiv.org/abs/2411.09347v2) for SSA,
and [Egger, Møgelberg and Simpson](https://arxiv.org/abs/1209.4268v2)
for linear-use CPS in EEC. For institutions see
[Goguen and Burstall (1992)](https://doi.org/10.1145/147508.147524) and
[Silmaril's room presentation](../../../Silmaril/Logic/Institution/Basic.lean).
The diagram construction uses
[Mathlib's Kleisli adjunction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Monad/Kleisli.html).

With the repository's pinned toolchain and dependencies, run

```sh
lake build --wfail +Silmaril.SSA.CalculusInstitution.Native +Silmaril.SSA.CalculusInstitution.Examples +Silmaril.SSA.CalculusInstitution.Diagram
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.Native
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.Examples
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.Diagram
lake build --wfail +Silmaril.SSA.CalculusInstitution.IndexedAmbient
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.IndexedAmbient
```
