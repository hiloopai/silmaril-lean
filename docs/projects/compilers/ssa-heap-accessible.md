# Accessibility of Neel Krishnaswami’s local heap monads

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*A commutative state monad over heaps*, `notes/heap-monad.md` in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
In §6 he suggests accessibility as a sufficient route to reflexive
coequalizers of algebras and leaves accessibility unchecked.
The following are new proofs answering that question, including the
partial variant in §4.5. The independent
[construction of all algebra coequalizers and the separating tensor](ssa-heap-local.md#eilenbergmoore-algebras)
does not rely on this result.

## Result and size

The local endofunctors in §§4.1 and 4.5 preserve every small filtered
colimit. The regular cardinal is **ℵ₀**. The result holds for any
infinite atom type `A` with decidable equality and any base `H` with
`SSA.NomSepAlg A H` and [`HeapLocal.Store A H`](../../../Silmaril/SSA/HeapLocal/Store/Defs.lean).
It includes the pinned `SSA.Heap A` and `HeapSlice.ValueHeap A V`
for every nominal value type `V`, including empty types. No countability
bound on atoms, heaps or values is needed.

Carriers, atoms, heaps and values are in `Type 0`. The category
`HeapSlice.Family A H` has objects in `Type 1` and homs in `Type 0`.
Diagram objects and arrows are in `Type 0`. Mathlib's
`Functor.IsCardinalAccessible` concerns preservation at that size.
The base and both Eilenberg–Moore categories are **locally finitely
presentable** at this size. In particular they have all small
colimits and satisfy the category accessibility hypothesis often
imposed alongside functor accessibility. The result concerns
the local monads. The global state transformer takes arbitrary
finitely supported functions of a heap and is outside this result.

## Public API

Import [`Silmaril.SSA.HeapAccessible.Thms`](../../../Silmaril/SSA/HeapAccessible/Thms.lean).
Names below are in `Silmaril.SSA.HeapAccessible`. The endofunctor is
`(HeapLocal.monadOver A H b).toFunctor`. Total mode is `false`, partial
mode is `true`.

| Declaration | What it proves |
| --- | --- |
| [`sliceColimit` and `hasColimits`](../../../Silmaril/SSA/HeapAccessible/Colimit/Defs.lean) | Renaming and the exact footprint descend through Mathlib's Set colimit. Each element inherits a finite support from a representative. Only a nominal base is needed. |
| [`reaches_support`](../../../Silmaril/SSA/HeapAccessible/Support/Thms.lean) | In a filtered diagram an element's image reaches its colimit's least support at some stage. |
| `restriction_lifts` | If two values at one stage have equal restricted images in the colimit, their images are already equal modulo the original binders at some later stage. |
| [`computation_lifts`, `computation_eq_lifts`, `mappedColimit`](../../../Silmaril/SSA/HeapAccessible/Computations/Thms.lean) | Joint surjectivity and eventual equality exhibit the image cocone as a colimit in the slice. |
| `preservesColimit`, `preservesFiltered`, `finitary`, `accessible`, `accessibleAt` | Preservation for each filtered diagram, finite accessibility, existential accessibility and accessibility at every regular cardinal in `Cardinal.{0}`. |

### Why the bound is finite

A successful computation returns one value under a finite restriction.
Lifting that value preserves the footprint, so the same heap and
binder satisfy the domain condition. A failure can be lifted at any
stage of the nonempty diagram.

Equality takes more work. A name in the support of a representative
may disappear in the colimit. Swap it with a name fresh for that
representative. The swap fixes the colimit element, so filtered
equality gives a later stage at which the swap fixes the image. The
fresh name is still absent there because equivariant maps can only
shrink support. The swapped name must therefore be absent too.
Repeating for finitely many names yields `reaches_support`.

The pinned restriction relation tests a permutation on the least
support of the first value. Once that support has stabilized, the
permutation witnessing equality in the colimit satisfies the same
binder conditions at the later stage. One more application of
filtered equality identifies the renamed values. This argument
allows noninjective transition maps.

## Presentability of the base and the algebras

[`locallyFinitelyPresentable`](../../../Silmaril/SSA/HeapAccessible/Presentable/Thms.lean)
holds for any nominal base `H` over the same infinite atoms. This
part needs neither a separation algebra nor a store.
`finitelyAccessibleBase` and `accessibleBase` give the category
accessibility classes directly.

* A [`Shape`](../../../Silmaril/SSA/HeapAccessible/Generators/Defs.lean)
  specifies a finite set of names and a footprint supported by it.
  `probe s` is the orbit of the tuple of those names. Its elements
  are finite permutations modulo agreement on the specified set.
  The footprint follows the permutation. Maps out are determined
  at `origin s`, the class of the identity.
* [`probe_lifts` and `probe_eq_lifts`](../../../Silmaril/SSA/HeapAccessible/Generators/Thms.lean)
  give finite presentability. Lifting the image of the origin
  requires the support bound for the tuple. `reaches_support`
  supplies that bound without requiring injectivity.
* Every element of every family occurs as the image of an origin.
  The shapes form a small set. Their maps separate arrows and
  detect proper subobjects, giving `strongGenerator`.
  Mathlib supplies the strong generator criterion of Adámek and
  Rosický, *Locally Presentable and Accessible Categories* (1994),
  Theorem 1.20.

Separately import
[`Silmaril.SSA.HeapAccessible.Algebras.Thms`](../../../Silmaril/SSA/HeapAccessible/Algebras/Thms.lean)
for the results on the actual Eilenberg–Moore categories.

* [`createsFiltered`](../../../Silmaril/SSA/HeapAccessible/Algebras/Defs.lean)
  applies Mathlib’s monad theorem to the filtered colimits preserved
  by the endofunctor. Thus `forgetFinitary` holds. These proofs
  depend only on filtered colimits in the base and their preservation.
* The free/forgetful adjunction gives `freeProbe_presentable` and
  `algebraGenerator`. The free tuple probes form a small strong
  generator of finitely presentable algebras.
* `hasAlgebraColimits` combines the independently proved
  [algebra coequalizers](../../../Silmaril/SSA/HeapLocal/Coequalizer/Thms.lean)
  and [coproducts](../../../Silmaril/SSA/HigherEEC/AlgebraSums.lean).
  The same generator criterion gives `locallyFinitelyPresentableAlgebras`
  and `finitelyAccessibleAlgebras`.

The proof of accessibility of each monad and of the base is independent
of algebra coequalizers. The additional local presentability theorem
for algebras uses those coequalizers. It does not establish a general
implication about coequalizers for monads on arbitrary categories.

## Clients and checks

The [public tests](../../../Silmaril/SSA/HeapAccessible/Tests.lean)
exercise these interfaces. This standalone client uses the same imports.

```lean
module

import Silmaril.SSA.HeapAccessible.Thms
import Silmaril.SSA.HeapAccessible.Algebras.Thms

open Silmaril.SSA.HeapAccessible Silmaril.SSA.HeapLocal Silmaril.SSA.HeapSlice
open CategoryTheory Limits
variable (A : Type) [DecidableEq A] [Infinite A]

example : (monad A false).toFunctor.IsFinitelyAccessible.{0} := finitary A (SSA.Heap A) false

example : (monad A true).toFunctor.IsAccessible.{0} := accessible A (SSA.Heap A) true

example (V : Type) [SSA.Nom.Nominal A V] (b : Bool) :
    PreservesFilteredColimitsOfSize.{0, 0} (monadOver A (ValueHeap A V) b).toFunctor :=
  preservesFiltered A (ValueHeap A V) b

example (b : Bool) : IsLocallyFinitelyPresentable.{0} (monad A b).Algebra :=
  locallyFinitelyPresentableAlgebras A (SSA.Heap A) b
```

```sh
make check CHECK_TARGETS='+Silmaril.SSA.HeapAccessible.Thms +Silmaril.SSA.HeapAccessible.Algebras.Thms +Silmaril.SSA.HeapAccessible.Tests'
lake env leanchecker --fresh Silmaril.SSA.HeapAccessible.Thms
lake env leanchecker --fresh Silmaril.SSA.HeapAccessible.Algebras.Thms
```
