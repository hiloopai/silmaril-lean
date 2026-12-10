# Lem library collections

## The opaque map type

Import [`Library.Collections.Types.Defs`](../../../Silmaril/Logic/Lem/Library/Collections/Types/Defs.lean)
to protect the two-parameter nominal head `Map.map`. Bind `mapHead` to
`mapMeaning` in the initial model, then include the head in the protected
list passed to `Datatype.Adapter.prepareOver`. `Maps D` says that the final
type table retains this interpretation. `Maps.carrier` identifies each
instance with a partial function `K → Option V`.

Protection confers no lexical visibility. The ordinary datatype component
handles [`type map 'k 'v`][map] and qualified imports. The
[regression](../../../Silmaril/Logic/Lem/Library/Collections/Map/Tests.lean)
passes an actual table through a monomorphic imported identity
function for both prover targets. It rejects an absent or unary head.

## Finite maps and the two unions

[`Map.Thms`](../../../Silmaril/Logic/Lem/Library/Collections/Map/Thms.lean)
specifies domain, graph and range. Given decidable key equality,
`finite_domain_iff` shows that exactly the tables with finite domain
are the observations of a unique Mathlib `Finmap`. The graph is finite
exactly when the domain is finite. The domain equations prove closure
under updates, deletions, union and value mapping. The observation
theorems commute with empty, insertion, erasure and union on `Finmap`.
No enumeration of the key or value type is required.

The [pinned representation directives][union] select [HOL4 `FUNION`][hol]
and [Isabelle `++`][isa]. `Map.prefer m n` looks in `m` first. The
Isabelle operation looks in `n` first. `prefer_comm_iff` gives the
necessary and sufficient condition for the two values to agree.
The maps must agree on the intersection of their domains.

The full carrier includes infinite maps. Only its finite-domain part
represents HOL4 finite maps. These observations do not establish
agreement of the external kernels or check foreign text.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Map.Tests'
```

[map]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L14-L18
[union]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L275-L279
[hol]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/finite_maps/finite_mapScript.sml#L849-L867
[isa]: https://github.com/isabelle-prover/mirror-isabelle/blob/ad640156771c19de787b9931c865089f9e1fd340/src/HOL/Map.thy#L14-L27

## Characteristic functions and partial operations

[`Sets.Thms`](../../../Silmaril/Logic/Lem/Library/Collections/Sets/Thms.lean)
proves the inverse laws between Boolean characteristics and Mathlib
sets. Membership, union, intersection and difference can run directly.
Insertion and list conversion use decidable element equality. Converting
an arbitrary predicate to a characteristic uses classical decisions.

* [Set.set_case][cases] dispatches on empty, singleton and all remaining
  sets. [Set_extra.choose][choose] needs a nonempty set.
* A list without duplicates containing exactly the members exists
  precisely for finite sets. Its length is the cardinality. Sorting by
  a transitive, total and antisymmetric Boolean relation gives a unique
  ordered enumeration. HOL4's direct `toOrderedListBy` binding is
  `ARB`. The [selected ordinary definitions][order] differ.
* [Set_helpers.fold][fold] admits the results of folding an enumeration.
  Commuting actions give uniqueness. [Map_extra.fromSet][fromSet] has
  a pointwise lookup law for every traversal. For a table, enumerate
  its graph under the finite-domain hypothesis.
* [Relation.transitiveClosure][closure] contains the input and is the
  least transitive superset. The empty relation has no positive paths.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Sets.Tests'
```

[cases]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L204-L220
[choose]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L20-L33
[order]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L83-L112
[fold]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_helpers.lem#L25-L40
[fromSet]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map_extra.lem#L35-L69
[closure]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L620-L630
