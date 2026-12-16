# Neel Krishnaswami’s nominal families over heaps

**Neel Krishnaswami** wrote *A commutative state monad over heaps*,
`notes/heap-monad.md` in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md).
This topic adds Lean proofs for the category and the restriction lemmas
of §§1–3. The original development in namespace `SSA` is unchanged.
New names below are in `Silmaril.SSA.HeapSlice`.

## Using the heap category

Import [`Silmaril.SSA.HeapSlice.Thms`](Thms.lean). Fix a type `A` of
names with decidable equality. An [`Obj A`](Defs.lean) has a carrier,
a nominal action, a footprint `fp` in `SSA.Heap A` and the equivariance
law `fp_smul`. Write `x : X` for an element and `X.fiber h` for a value
over a particular heap. A map `Hom X Y` (also `X ⟶ Y`) has a function
`toFun` and laws `map_smul` and `map_fp`. Composition is in diagram order.

| Note | Construction |
| --- | --- |
| §2.2 | [`tensor X Y`](Tensor.lean) has projections `fst`, `snd`, composite footprint `fp` and witness `join`. Use `pair x y hd` for disjoint owned domains. `pair_fp` and `pair_eta` recover the union and the original pair. |
| §§2.2, 2.4 | [`monoidal`, `symmetric`](Monoidal.lean) are Mathlib instances. The unit is `unit A (SSA.Heap A)`. The pentagon, triangle, two hexagons, symmetry and naturality are proved by comparing entries. |
| §§2.3–2.4 | [`wand X Y`](Functions.lean) consists of finitely supported pairs of a footprint and a function on compatible arguments. [`ev`, `curry`, `uncurry`](Currying.lean) evaluate and transpose maps. `applyWand`, `applyWand_fp` and `applyWand_curry` work directly with heap disjointness. |
| §2.4 | [`adjunction X`](Adjunction.lean) gives `tensorRight X ⊣ internalHom X`, with `counit_eval`. Braiding supplies the left tensor convention of Mathlib's `MonoidalClosed` instance. |

Disjointness compares **domains**. Stored names, argument supports and
closure supports may overlap. The function has no required behavior
outside its domain. Its permutation action renames the footprint, applies
the inverse permutation to the argument and renames the result.
`Split.supports_sectionAt` works for any support of the parameter.
`curry_support` and `Split.app_support` give the least-support bounds for
currying and application when the names are infinite.

## Arbitrary nominal cell values

Section 1.2 allows a more general value type than the pinned
`SSA.Val A`. Import [`HeapSlice.ValueHeap.Thms`](ValueHeap/Thms.lean)
and use `Family A (ValueHeap A V)` with a nominal value type `V`.
The separating tensor and closed structure work through the same
`SSA.NomSepAlg` interface. The names in this table belong to `ValueHeap`.

| Result | Declarations |
| --- | --- |
| Finite partial maps and (M1)–(M4) | [`join_iff`, `union_comm`, `compatible_left`, `compatible_right`, `union_assoc`, `smul_union`](ValueHeap/Algebra.lean), `SSA.SepAlg.join_emp` and [`union_dom`](ValueHeap/Defs.lean) |
| Least support | `supp_eq` includes every key and the support of each stored value. `supp_single` computes the one-cell case. `w1` proves that the support of a join is the union of the two supports. |
| Specialization to `SSA.Val A` | `pinned` is the fieldwise bijection with `SSA.Heap A`. `pinnedIso` and `pinned_join` preserve renaming and characterize joins in both directions. `pinnedFamilies` is the category equivalence. |
| Compatibility with §2 | `pinnedPoints`, `pinnedUnit`, `pinnedTensor` and `pinnedWand` compare the constructions under that equivalence. `pinnedBraided` gives the strong symmetric monoidal functor laws. `pinnedHom` is natural in the result. |

The support proof maps the keys to a pinned heap of zeros via `shape`.
This reuses the original domain bound. Fixing the heap and a key fixes
the value at that key. Conversely, fixing all keys and the supports of
their values fixes the heap. Only the least-support results require
infinite names. The algebra even admits an empty value type. In that
case every domain is empty, so the obstruction to fibrewise separating
conjunction requires a non-unit resource separately.

## Slice structure and dependent functions

Import [`HeapSlice.Convolution`](Convolution.lean) for §§2.1, 2.4–5.
[`overEquivalence`](Over.lean) identifies `Family A W` with Mathlib's
`Over (nominalSet A W)`. The target of the faithful `forget` functor is
the category of nominal sets, implemented as families over a singleton.
`forget_mono_iff` and `forget_pullback_iff` show that monomorphisms and
pullbacks can be checked there.

The [diagonal split](Cartesian.lean) gives the cartesian `product` and
`exponential` by requiring equal footprints. Choose `cartesian` and
`cartesianClosed` explicitly to keep the separating tensor as the default.
[`PB.isPullback`](Limits.lean) constructs pullbacks from pairs with equal
images. Finite limits, cartesian closure and a subobject classifier give
the elementary topos structure for all these slices, including nominal sets.

For an equivariant map of bases `f`, [`BaseChange.adjunction`](BaseChange.lean)
and [`prodAdjunction`](DependentProduct.lean) prove
`sigma f ⊣ reindex f ⊣ pi f`. The dependent product consists of finitely
supported sections that return a value above each argument.

**New proof of Krishnaswami's §2.5 conjecture.** Let `R := separation A (SSA.Heap A)`.
`R.D` records two disjoint heaps and their uniquely determined union.
Its projections are `R.left` and `R.right`, and `R.merge` returns the union.
`R.tensorIso X Y` identifies tensor with Σₘ(π₁* X × π₂* Y).
Transposing this composite and invoking uniqueness of right adjoints gives
`R.wandIso X Y` with target Π₍π₁₎(π₂* X ⇒ m* Y).
`R.dependentHomIso X` is natural in the result family. Both formulas
work for any `Split`, even without the monoid laws.

## Predicates and truth values

Import [`HeapSlice.Separation.Thms`](Separation/Thms.lean) for §§2.1, 2.5–6.

| Statement | API |
| --- | --- |
| Examples | [`pts`, `param`, `Spec`, `Split.Monoid.pureTensor`, `pureProduct`](Parameters.lean) |
| Terminal and classifier | [`terminal`](Cartesian.lean) uses the base with identity footprint. [`classifier`, `classifies`](Classifier.lean) classify every mono by a unique pullback of `truth` into `omega`. |
| Boolean structure | [`truthValues`, `unary`, `binary`](Truth.lean) describe maps into Ω and fibrewise connectives. [`orbitSubobjects`](Boolean.lean) identifies the subobject order with the powerset of permutation orbits. `subobjectBoolean_le` relates the transported algebra to the original order. |
| Separation | [`Predicate.rangeIsImage`](Images.lean) gives the universal property of the image. [`Predicate.range_tensor`, `Split.star`, `star_le_iff`](Separation/Defs.lean) give separating conjunction and its residual. `heapStar_iff` computes conjunction by disjoint union. `heap_no_fiberwise_star` rules out implementing it by any single map Ω × Ω → Ω given one location. |

**Correction to §2.1.** Predicate inclusion alone does not make an
arbitrary function a morphism. `Spec.exists_map_iff` requires equivariance
on the parameters for which the source predicate has a witness.
`Spec.constant_name_counterexample` uses a constant name and the swap
of 0 and 1. `Spec.map_eq_iff` proves the stated equality criterion.

## Generality and the pinned foundations

- **§1.1.** Krishnaswami’s [nominal theory](../Krishnaswami/Nom/Support/Thms.lean)
  supplies `smul_eq_of_eqOn_supp`, `mem_supp_smul`, `supp_map_subset`,
  `supp_prod` and `exists_perm_extend`. The general function bound (P3)
  is [`SSA.Seg.supp_apply_subset`](../Krishnaswami/Seg/NamesLaws/Thms.lean).
- **§1.2.** The [pinned heap](../Krishnaswami/Model/Heap/Thms.lean) stores
  numbers or names. `Heap.supp_eq` includes names stored in cells.
  `Heap.join_iff`, `Heap.union_comm`, `Heap.union_assoc` and the
  `SSA.NomSepAlg` instance supply (M1)–(M4).
- **§2.5.** `Family A W` works over any nominal base. `Split` is the
  graph of an equivariant partial operation. `Split.Monoid` adds a
  fixed unit, commutativity and partial associativity. Its `monoidal`,
  `symmetric` and `closed` constructions use neither cancellation nor
  a support law for joins. `separation` and `laws` specialize these to
  Krishnaswami’s separation algebras. General reassociation chooses a
  uniquely determined intermediate footprint.
- **§3.** [`normalized_eq_iff`](Names.lean) identifies equality of
  normalized classes with the exact permutation criterion of §3.1.
  `confined`, `fresh` and `apart` prove §3.2(a,b,e)
  for normalized representatives of [`SSA.Nom.Res`](../Krishnaswami/Nom/Restriction/Thms.lean).
  `Res.mk_inter_supp`, `Res.smul_mk`, `Res.supp_mk`,
  [`SSA.Seg.rmap`, `rmap_mk` and `smul_rmap`](../Krishnaswami/Seg/NamesIter/Thms.lean)
  already implement normalization, the action, (c) and (d).
  Infinitude suffices for the least-support and fresh-name arguments.
  The category and adjunction need no infinitude hypothesis.

The categorical constructions use small carriers (`Type`). The topos
results concern nominal sets and their slices. They do not assert a
general slicing theorem for arbitrary toposes. The computation monad,
locality and commutativity questions in §§4–6 are separate.

## Checks

[Examples](Tests.lean) check the two closed structures, the dependent
wand formula, simultaneous freshening, equality of hidden names, a closure
that remembers a name at the empty footprint, separate locations storing
the same name and a single cell storing two names.

```sh
lake --wfail build Silmaril.SSA.HeapSlice.Tests
lake env leanchecker --fresh Silmaril.SSA.HeapSlice.Tests
```

Krishnaswami credits A. M. Pitts, *Nominal Sets* (2013), P. W. O’Hearn
and D. J. Pym, *The Logic of Bunched Implications* (1999), and B. Day,
*On Closed Categories of Functors* (1970), for the background of §§1–3.
