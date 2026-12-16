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
`curry_support` gives the least-support bound for infinite names.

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
- **§3.** [`confined`, `fresh`, `apart`](Names.lean) prove §3.2(a,b,e)
  for normalized representatives of [`SSA.Nom.Res`](../Krishnaswami/Nom/Restriction/Thms.lean).
  `Res.mk_inter_supp`, `Res.smul_mk`, `Res.supp_mk`,
  [`SSA.Seg.rmap`, `rmap_mk` and `smul_rmap`](../Krishnaswami/Seg/NamesIter/Thms.lean)
  already implement normalization, the action, (c) and (d).
  Infinitude suffices for the least-support and fresh-name arguments.
  The category and adjunction need no infinitude hypothesis.

The focus here is the separating structure. The computation monad,
locality and commutativity questions in §§4–6 are separate.

## Checks

[Examples](Tests.lean) check the Mathlib instances, a closure that remembers
a name even with an empty footprint, and simultaneous freshening.

```sh
lake --wfail build Silmaril.SSA.HeapSlice.Tests
lake env leanchecker --fresh Silmaril.SSA.HeapSlice.Tests
```

Krishnaswami credits A. M. Pitts, *Nominal Sets* (2013), P. W. O’Hearn
and D. J. Pym, *The Logic of Bunched Implications* (1999), and B. Day,
*On Closed Categories of Functors* (1970), for the background of §§1–3.
