# Ordered finite products and coproducts

**Neel Krishnaswami** developed the calculi and binary presentations motivating
this extension. See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The *ssa-v2* revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.

- *λ_iter, EEC with iteration, and the label calculus*, `notes/lambda-iter-and-eec.md`,
  §§1.1–1.4, 2.1 and 3.2, and `lean/SSA/{Iter,EEC,Lab}/Syntax.lean`.
- *λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md`, §§1–3, and
  `lean/SSA/{Lex,Ord}/Syntax.lean`. Its §1 follows Jad Ghalayini and Neel
  Krishnaswami, [The Denotational Semantics of SSA](https://arxiv.org/abs/2411.09347v2),
  especially Figures 8–10 and 14–20.

The ordered encodings, quotient construction and comparison proofs here are
new Silmaril work. They leave the source calculi and their rules unchanged.

## Shared interface

Namespace `Silmaril.SSA.IndexedProducts`. The lightweight `Defs` header
provides `fold nil bin A` for any syntax or semantic carrier. On 0, 1 and 2
fields the results are respectively `nil`, `A 0` and `bin (A 0) (A 1)`.
Larger arities associate to the right in increasing index order. `Tuple` and
`Variant` use dependent functions and tagged dependent pairs. `BProd` and
`BSum` use the fold with `PUnit`/`Prod` and `PEmpty`/`Sum`.

`Split Raw Normal` takes an expansion, a quotation, and a proof of
`expand_quote`. Identical expansion defines the quotient relation.

## Values and computation

- [Thms](../../../Silmaril/SSA/IndexedProducts/Thms.lean) exports
  `prodEquiv A : Tuple A ≃ BProd A` and `sumEquiv A : Variant A ≃ BSum A`.
  Use `.symm` to unpack. `project_pack`, `pack_project`, `casesOn_inject` and
  `casesOn_eta` give the β/η rules. `prodEquiv_natural` and `sumEquiv_natural`
  compare componentwise application with recursive maps on binary values.
  `fold_map` handles syntax translations that preserve the binary constructor.
- [Coherence](../../../Silmaril/SSA/IndexedProducts/Coherence.lean) takes a
  specified enumeration `Fin n ≃ I` for named fields. `prodReindex` pulls
  projections back and `sumReindex` pushes tags forward. Both respect
  composition. `groupProd` and `flattenSum` handle variable row lengths,
  including empty rows. At row `i`, column `j`, Mathlib's
  `finSigmaFinEquiv_apply` gives the sum of the preceding lengths plus `j`.
  `project_groupProd` and `flattenSum_inject` specify every field and tag.
  Both comparisons commute with field maps.
- [Effects](../../../Silmaril/SSA/IndexedProducts/Effects.lean) compares two
  independent left-to-right sequences under any lawful Lean monad.
  `sequence_bind` allows an arbitrary continuation. `bind_casesOn` evaluates
  the scrutinee once and runs just the selected branch. Value permutations
  require no commutativity law. Swapping computations can change their
  observable behavior, as `swap_changes_trace` proves.
- [Rows](../../../Silmaril/SSA/IndexedProducts/Rows.lean) proves
  `sequence_rows` for tuples and `sequenceBinary_rows` for the unpadded
  encodings. For example, lengths 2, 0 and 1 group the first two fields,
  an empty row and the last field. Evaluating each row in turn is equal
  to evaluating the flat sequence and grouping the resulting values,
  including in an arbitrary monadic continuation. `bind_flattenSum`
  identifies nested case analysis with a single case on the flattened
  tag. `sequence_map_bind` allows pure representation changes on each
  result. These laws preserve the order of effects.

## Comparing institutions

[Institution](../../../Silmaril/SSA/IndexedProducts/Institution.lean) uses
[typed equational institutions](ssa-equations.md) and the existing category
of [rooms and corridors](../../../Silmaril/Logic/Institution/Room.lean).
A room isomorphism includes inverse sentence functions, inverse functors on
the **whole** model category, and satisfaction in both directions. Naturality
means they commute with signature maps and reducts.

1. For the same normalized judgments and models, give a `TermPresentation L`.
   Its `Raw a` is the raw term type at judgment `a`. Its `split a` must cover
   every binary term at that judgment. `Split.equiv` is Mathlib's computable
   quotient by the kernel of a map with a right inverse.
   `P.semantics A` evaluates classes by expansion. `P.iso A` gives a natural
   isomorphism to `A.institution`, and `P.coInsIso A` bundles it in coINS.
   Quotation is a literal inverse on classes. Source, link and judgment
   remain in the sentence.
2. For separately defined semantics over the same signatures, use
   `equationIso A B F β h`. Supply native equation bijections, a natural
   isomorphism `β : B.models ≅ A.models`, and agreement of the local equality
   test. The inverse satisfaction law and both naturality squares follow.
3. For different signature categories, [Signatures](../../../Silmaril/SSA/IndexedProducts/Signatures.lean)
   takes an equivalence `E : S ≌ T` and a natural isomorphism
   `e : I ≅ E.functor ⋙ J`. `reverseIso E e`, `forward_reverse` and
   `reverse_forward` compute the round trips as the room maps of the unit
   and inverse counit. `Split.signatureEquivalence` constructs such an
   equivalence for raw signature objects **provided their arrows are the
   arrows between expansions**. `Split.reindexIso` lifts a normalized
   comparison along it. A different, independently specified signature
   category needs its own equivalence proof.

## Concrete simple-type equations

[Presentations](../../../Silmaril/SSA/IndexedProducts/Presentations.lean)
compares `Profile.binary`, `.unaryBinary`, `.indexed` and `.mixed`.
The last profile admits both explicit binary and indexed constructors.
`Shape.expand` targets [Silmaril.Ty](../../../Silmaril/SSA/Isotope/Types/Defs.lean).
`Shape.expand_subst` and `Shape.expand_rename` include noninjective changes
of atoms. `Shape.mixed_not_injective` rules out inverting the expansion
on raw trees. Reassociation, permutation and unit deletion inside ordinary
binary nodes are not extra quotient rules.

For any algebra of binary type constructors on the objects of a category,
`TypeEquation.sat_raw` compares direct evaluation with the satisfaction of
the corresponding classes. Models are diagrams and arrows are natural
transformations. `TypeEquation.toBinary` and `compare` give natural
isomorphisms, with `compare_trans` independent of the intermediate profile.
On discrete generators `TypeEquation.separates` exhibits a free model
whose equality test distinguishes every pair of different expansions.

The example tests equality of interpreted **type expressions**. An actual
term calculus needs its own well-typed expansion, quotation and evaluation
comparison. These results alone do not validate an SSA-to-MLIR translation,
identify different binding disciplines, or allow reordering effectful terms.

## Categorical arrow equations and validation

The following names are in `Silmaril.SSA.IndexedProducts.Categorical`.
They apply to the part of a semantics that actually has the indicated
universal constructions. In particular, a monoidal tensor need not be a
categorical product, and a Kleisli category need not have the products
of its base category.

1. [Categorical](../../../Silmaril/SSA/IndexedProducts/Categorical.lean)
   constructs projections and injections for the same unpadded `fold`.
   `fanLimit` needs a terminal object and chosen limiting binary fans.
   `cofanColimit` needs an initial object and chosen colimiting binary
   cofans. The induction starts separately at 0 and 1 and uses
   Mathlib's `extendFanIsLimit` and `extendCofanIsColimit` from arity 2.
2. [Comparisons](../../../Silmaril/SSA/IndexedProducts/Comparisons.lean)
   gives `productIso` and `coproductIso` from independent indexed choices
   to these folds. The comparisons preserve projections and injections,
   are natural in all component arrows and compose through any third
   choice. [TypeComparisons](../../../Silmaril/SSA/IndexedProducts/TypeComparisons.lean)
   identifies both isomorphisms in `Type` with the executable encoders
   **and decoders** via `productComparison_types` and
   `coproductComparison_types`.
3. [Endpoints](../../../Silmaril/SSA/IndexedProducts/Endpoints.lean)
   interprets a shape as a functor of the assignment to atoms.
   `mixedLayout` uses the given indexed representation for indexed nodes
   and the binary fold for ordinary nodes. `endpointIso` compares any
   two layouts naturally, even for nested alternating products and sums.
   `endpointIso_trans` removes an intermediate choice.
4. [Arrows](../../../Silmaril/SSA/IndexedProducts/Arrows.lean) uses
   `Port.typeOf` to check a tree against a binary type. With canonical
   endpoint conversions `a` and `b`, `Arrow.expand` sends `f` to
   `a.inv ≫ f ≫ b.hom`. `Arrow.split` supplies quotation. Two raw
   arrows with different physical endpoint trees represent the same
   class exactly when their transported arrows coincide. `Arrow.comp`
   inserts the conversion if the intermediate trees differ.
   `Arrow.expand_comp` proves this composes correctly.

In [Diagram](../../../Silmaril/SSA/IndexedProducts/Diagram.lean),
`V : S ⥤ Cat` assigns an arrow category to each signature and a functor
to each link. Give an interpretation `ρ` of atomic sorts, binary choices
`B` and a layout `L` in each local category. A judgment is a pair of
binary types. Models into `D` are functors and model morphisms are
natural transformations. A link precomposes the model. Because the
equation retains its local source, the link functor need not strictly
preserve the chosen products or coproducts.

`Diagram.iso V ρ B L D` identifies the mixed quotient and binary
institutions, over the same signatures and model categories.
`Diagram.sat_parallel` proves agreement with direct evaluation when
the physical ports agree. More generally, `Diagram.sat_iff` compares
the inlined, transported arrows. `Diagram.validate` needs decidable
equality **only for the target hom-set being compared**.
`validate_sound` gives satisfaction in any target diagram.
`validate_iff` gives completeness for the family of all endodiagrams
of the target arrow category, which includes the identity.
An individual nonfaithful diagram can equate distinct arrows.

[Validation](../../../Silmaril/SSA/IndexedProducts/Validation.lean)
exhausts the eight Boolean inputs of a selector with three fields and
two tagged exits. `Validation.accepts` and `rejects` compute in the
kernel. The invalid candidate reads the second field on an exit where
it should read the third. `accepted_valid` derives satisfaction in all
diagrams. To apply this test to a compiler, one must still interpret
both programs as arrows, justify that interpretation for the intended
observations and provide the target equality decision. No decision
procedure for general program equivalence is assumed here.

## Applications in the library

- [Indexed λ_iter, λ_lab and EEC†](ssa-indexed-krishnaswami.md) use
  `TermPresentation` for four native judgments and
  `SSA.Indexed.expansionIso` for changes of instruction profiles.
- [Pure multi-result MLIR](mlir-ssa.md) uses the fold for operands and
  results, and the value isomorphism for independent packed models.
  Its guide states the operational assumptions for the translation.

## Build

Run this from the root with the pinned Lean toolchain and Lake dependencies.

```sh
T=Silmaril.SSA.IndexedProducts
make check CHECK_TARGETS="+$T.Rows +$T.Validation +$T.Signatures"
```
