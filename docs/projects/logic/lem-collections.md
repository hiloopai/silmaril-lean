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

## Scoped external specifications

[`Catalog.Defs`](../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Defs.lean)
lists the declarations without selected source definitions. There are 55
for HOL4 and 57 for Isabelle. HOL4 defines `Map.delete` and
`Relation.relId` in Lem. In particular, this list excludes the ordinary
`Set.map`, `Map.fromList`, `Map_extra.fromSet`, `Relation.relComp`
and recursive definitions. The adapter never handles `let` jobs.

Pass a `Supply D`, the existing adapter and its
`Component (Classes.Adapter.rules t) policy D` to `Collections.over`.
For finer composition use `rules` and `hooks`. The same class component
reads the frozen signatures and records the qualified definition.
`checkSource` checks the target, owner, spelling, ASCII alias, freshness,
resolved type and exact ordered class requirements. It also checks
the projected runtime dictionaries against the frozen inventory.
SetType and MapKeyType have no active methods on either prover.
Their class identities and positions remain distinct. Theory imports are
scoped metadata. Backend replacement directives remain separate.

`install` returns a derivation of the collection rule.
[`named`, `Realized.map` and `Realized.shallow`](../../../Silmaril/Logic/Lem/Library/Collections/Adapter/Thms.lean)
recover the qualified operation, preserve it through later definitions
and apply it to any dictionary prefix. `installedOver` can invert a
job of a combined policy when other rules cannot install that same
specification and publication. `key_injective` proves unambiguous
operation identity. No foreign implementation is inferred from a name,
a quotation or a class instance.

`Carriers.executable` provides membership and Boolean set operations,
empty and universal sets, empty maps, target-specific union, domain and
the two map images. Lookup needs a `Results` codec for `Maybe.maybe`.
These are internal interpretations. In particular, the upstream
`Map.mapi` warning still applies. Uninterpreted slots fail installation.
A supplied abstract value has an import equation only. Prover
interpretations use extensional sets and maps. Agreement with a custom
comparison or equality dictionary needs a separate law for that dictionary.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Adapter.Tests'
```

## Full characteristic interpretations

Use [`Carriers.mathematical`](../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Logical.lean)
with explicit imports. It uses classical equality and proposition
decisions. `Op.needs` identifies each remaining dependency.
[`available`](../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Thms.lean)
gives the exact availability criterion and `extends_exec` preserves
every executable value.

`Supply.supplement base extra` preserves supplied values and reserves
lookup for the base codec. `Carriers.supplement_mathematical` proves
that supplementing the executable supply with the mathematical one
gives exactly the mathematical supply for the same carriers, target
and codec. With a common base, `Supply.supplement_eq_iff` requires
equal optional interpretations at each missing slot other than
lookup. Two imports with the same name and type can still differ.

* Internal operations include insertion, deletion, graph and range,
  finite and inclusion tests, set cases, identity and positive closure.
  `elts_encode` and `encode_elts` prove both directions of the
  characteristic interpretation. The decoded equations compare sets
  by membership and tables by lookup.
* For choice the caller supplies behavior on empty sets. For size,
  enumeration, fold, map entries and Isabelle ordered conversion the
  caller supplies behavior on infinite inputs. No specified result
  depends on that parameter. A concrete traversal of a finite set
  witnesses `Folds`. Its result need not agree with a backend for
  noncommuting actions. Ordered enumeration uses a lawful Boolean order.
* `foreign_eq` preserves abstract interpretations unchanged. These
  include the comparison-based declarations without prover bindings,
  the [extrema][extrema] and HOL4's `ARB` for ordered conversion.
  The source class prefix alone supplies no ordering or equality laws.
  The model gives a mathematical keyed image on both targets and
  swapped deletion on Isabelle even where no replacement is specified.

The [kernel regression](../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Tests.lean)
links every declaration of Set_helpers on both targets and
re-exports `fold` through a second file. Its five dependencies are
header slices. The client prepends the mathematical collection
interpretation to the prepared Standard adapter, sharing its classes
and carriers. Given commuting actions and an enumeration, the import
equals the list fold for every off-domain interpretation.
Applying the import to the [fromSet][fromSet] action yields each key's
mapped value precisely on the input set, assuming finiteness and
decidable key equality. This specialization does not link the
`Map_extra.fromSet` body.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Catalog.Tests +Silmaril.Logic.Lem.Library.Collections.Adapter.Tests'
```

[extrema]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L571-L590

## Target representation obligations

Pass `(some ⟨p.maps⟩)` as the last argument of `over` or `hooks`
to check the opaque map type directives. The adapter requires a local
declaration, type formation of the two-parameter application, the
actual carrier law, and the selected spelling `fmap` or `Map.map`.
The recorded directive leaves the finite-domain restriction intact.

The [printer table](../../../Silmaril/Logic/Lem/Library/Collections/Adapter/Printers.lean)
recognizes 50 HOL4 and 57 Isabelle term representations. It reuses
the list library's token, operator and application checks.
[Additional signatures](../../../Silmaril/Logic/Lem/Library/Collections/Adapter/Sites.lean)
guard directives on ordinary definitions. The subject must resolve
locally with the selected lowered scheme. Formal operands, target
syntax, locks and duplicates are checked. `Declaration.printer_preserves`
and `Declaration.mapType_preserves` show that the runtime is unchanged.
A checked printer is a retained obligation with no native correctness
claim. In particular, the pinned [`Map.all` body][all] conjoins the
predicate and lookup test under unrestricted quantification. Its
printer alone cannot justify an equation with bounded quantification.

[all]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L231-L243

## Specifications without a prover implementation

At the pinned revision 15 comparison-parameterized declarations in
[Set][set-by], seven in [Map][map-by] and two in [Relation][closure]
have neither a selected source body nor a HOL4 or Isabelle printer.
These slots have no explicit empty replacement either.

Compose `Collections.Unavailable.adapter t D lib` before the collection
installer. Use the same supply for both. For absent slots it requests
the common [type-only publication][unavailable]. The adapter checks the
resolved scheme, owner, unaliased spelling and freshness. The linker
retains the original type parameter names, locks the primary spelling
and checks the exported signatures against both runtime tables. A
qualified homonym from another module remains usable. The local name
cannot fall back to that earlier import.

[`eligible_iff` and `count`](../../../Silmaril/Logic/Lem/Library/Collections/Unavailable/Thms.lean)
characterize the 24 slots on both targets. `candidate_missing` excludes supplied imports.
`checked` and `preserves` give lexical type formation, the common
publication rule and an unchanged frame. `absent` uses the original
job and `Build.separated` to rule out both a constant and a numeric
family at its key in the final world and every preceding world.
The common source and continuation checks establish separation.

Standard uses [`extendedHooks`](../../../Silmaril/Logic/Lem/Library/Collections/Unavailable/Extrema.lean)
to retain the two [Set extrema][extrema] as well when no interpretation
is supplied. The linker checks both the original SetType and Eq
requirements in order and the target projection. The underlying
signature goes in the type-only registry. The locked source retains
its full prefix. HOL4 selects `ARB` and Isabelle selects named
printers. Each printer is checked against the preceding local entry.
The class requirements supply no order on elements.

`Extrema.checked` and `Extrema.retained` recover the source and printer
conditions. `Build.qualifiedUnavailable` recovers type formation and
the registry entry from an installation job. Given separation and an
extension to the final world, `Build.qualifiedAbsent` excludes both
runtime bindings at that key. [The source client](../../../Silmaril/Logic/Lem/Library/Collections/Client/Extrema.lean)
checks both targets, mutations and attempted calls from a later file.
Ordered conversion remains a real dependency of `setCompareBy`.

[unavailable]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Unavailable.Tests'
```

[set-by]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L48-L73
[map-by]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L26-L32

## Imports through Standard

`Standard.linkSources` installs the executable supply and the map carrier
on both targets. For a typed shallow import, check
`d.development.files.jobs.any (Client.installs op)`. The test uses
the signature job's key and publication. The
[realization theorem](../../../Silmaril/Logic/Lem/Library/Collections/Client/Thms.lean)
recovers the value from the Standard policy and the extension to the
final world. `Client.lookup_realized` also recovers the selected
optional-result codec. `Client.hasCodec` gives the presence proof for
`Client.read`. With a canonical key and a lookup installation,
`Client.read_eq` proves that decoding the imported value at any key
returns the original table entry.

The [kernel regression](../../../Silmaril/Logic/Lem/Library/Collections/Client/Tests.lean)
parses the Maybe datatype, map head, class, [lookup][lookup], union
and the selected printers. It re-exports both operations from another
module and reads the merged table through that lookup. For arbitrary
keys, tables and dictionary prefixes, HOL4 prefers the first entry
and Isabelle prefers the second. Both return absence exactly when
both entries are missing. The unions agree exactly when the input
tables agree on shared keys. The HOL4 finite-map comparison still
requires finite domains.

The [executable regression](../../../Silmaril/Logic/Lem/Library/Collections/Adapter/Tests.lean)
uses `CrossTarget.linkSources` to check shared source identities and
signatures before running [findWithDefault][default], [find][find] and both
[relation conversions][convert]. It tests both branches of lookup
through the declared Maybe constructors, uses find only on a present
key and observes a directed relation at two different pairs.
The sources are slices. In particular, Maybe uses its ordinary
`fromMaybe` body without the later prover-specific replacement.
These tests do not establish that the complete dependency files link.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Adapter.Tests +Silmaril.Logic.Lem.Library.Collections.Client.Tests'
```

[lookup]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L117-L122
[default]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L138-L141
[find]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map_extra.lem#L17-L24
[convert]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L32-L36

### Checking the original installation in other models

[Collections.Installation.Thms](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Thms.lean)
supplies Whole callbacks for the six collection modules. For a linked
setup `c`, combine `Installation.standard c.prepared c.incl` with
the other bundles using `Bundle.union`. Keep `c.hooks` when calling
`readerWith`. If HOL4 uses `Ordered.policy p arb`, include
`Installation.ordered p arb incOrdered` as well. The latter requires
the inclusion of that policy in the active one. Under an outer
`Unfoldr.rules` use `Component.right` for this inclusion.

The [live checker](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Defs.lean)
validates the scoped signature, ASCII alias, publication, projected
class requirements in order, exact polymorphic input and single
definition note. `Binding.input` identifies the same symbol in the
initial component. `linked` requires an occurrence in the actual
history and an admitted model. `target_exports` instead takes a target
model satisfying the compiled defining equations. Both give equality
of the export and the incoming symbol through the actual suffix.

By `Exports.reference_iff`, a lifted implementation describes the
export exactly when it describes that symbol. `Exports.apply` then
removes the ordered dictionary prefix. Arbitrary candidate inputs may
depend on those dictionaries. In the designated runtime,
`Binding.realized` gives the supplied operation directly. The
[map union biases](#finite-maps-and-the-two-unions), finiteness
conditions and [HOL4 choice of an arbitrary function](#hol4-arbitrary-ordered-conversion)
still apply.

The [type-only checker](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Unavailable.lean)
requires a missing supply and checks either an unchanged world for
a comparison specification or a single qualified note for an extremum.
`typeOnly_valid` gives unchanged lookups and interpretations.
`Missing.absent` rules out both ordinary and specialized symbols
throughout a separated build containing the job.

The [kernel fixture](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Tests.lean)
reads both supplemented profiles and rejects a same-scheme substitution,
a changed note, reordered requirements and an extra step.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Installation.Tests'
```

## Bounded and unbounded set iteration

[Set.leastFixedPoint][set-bounded] returns the current set at zero
fuel. Otherwise it computes `f x`, returns `x` if `f x ⊆ x` and
recurs at `f x ∪ x` with one less unit of fuel.
[Set_extra.leastFixedPointUnbounded][set-unbounded] omits the fuel
test. The following results concern these equations. They do not
require replacing the ordinary definitions with library slots.

[Sets.Iteration.Thms](../../../Silmaril/Logic/Lem/Library/Collections/Sets/Iteration/Thms.lean)
distinguishes the results of iteration from the mathematical closure.

* For any set transformer, `rows` and `unique` characterize bounded
  evaluation. The sequence contains the seed and increases with fuel.
  `returns` describes the partial result exactly. A set must occur
  in the sequence and pass the subset test. `domain` and `diverges`
  characterize finite stabilization and perpetual strict growth.
  `graph` identifies the graph with the parameterized least relation
  generated by the Elgot return and continuation rules.
* `agrees` forces every total solution of the unbounded equation
  to agree on that domain. At any particular divergent input,
  `arbitrary` realizes every proposed result in a total solution.
  The construction uses a uniform, explicit parameter on divergent
  inputs. It makes no independent choices along the same run.
* `finite_growth` gives a sufficient fuel bound. If a finite
  set contains all new elements at every stage, its cardinality
  suffices. The seed may be infinite. No monotonicity is needed.
* For a monotone transformer `F`, `least` is the parameterized
  least fixed point of `X ↦ F X ∪ seed`. It increases with the seed.
  `least_isLeast` gives leastness among closed supersets.
  `exact_iff` characterizes sufficient fuel by closure of the
  bounded result. `returns_least` still requires finite attainment.
  `finite_least` uses the number of elements in the closure outside
  the seed. `fixed_iff` checks whether `F` itself recovers all
  seed elements. The empty seed gives the usual least fixed point.
* `union_eq_iff` requires precisely closure of the union of finite
  stages. `union_eq` suffices if `F` preserves that one union.
  Attainment of the union at a finite stage is a separate condition.

[Core.Thms](../../../Silmaril/Logic/Lem/Library/Collections/Sets/Iteration/Core/Thms.lean)
uses the collection carriers for an arbitrary pointed element type.
`slots` identifies the two operations in the mathematical supply.
`branch_eq` follows from the certified subset and union operations.
`bounded_iff` characterizes the decoded function by the two
recursive equations over Core values. `unbounded_iff` transfers
the unbounded equation, and `on_domain` identifies its results
on finite successful runs. Applying these theorems to a file requires
the equations of the particular linked recursive declaration.

[Examples](../../../Silmaril/Logic/Lem/Library/Collections/Sets/Iteration/Examples/Thms.lean)
include the negation and doubling-modulo-five tests on mathematical
sets. The capped successor example needs exactly one step per new
element. Uncapped successor preserves finiteness and grows forever
from the empty seed. Erasure preserves the seed during iteration
even though the transformer discards it. A nonmonotone function
on sets of Booleans terminates without yielding a least closed set.

The predicates, subset decisions and partial iterator here are
mathematical. The [linked iteration theorems][set-iteration] recover
these equations from the original recursive exports in a reduced
batch. The native replay below checks the printed assertions separately.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms +Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Thms'
```

[set-bounded]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L668-L687
[set-unbounded]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L146-L158

## Empty sets, choice and the source image

[Choice](../../../Silmaril/Logic/Lem/Library/Collections/Client/Choice.lean)
checks all four [empty-set assertions][set-empty] and the two
[polymorphic choice lemmas][choose-claims]. The two choice statements
have different scopes. `choose_sing` quantifies over the element
inside the body. `choose_in` has the set as a local input.
`proved` accounts for all six keys, lines, type parameter counts
and context sizes in the reduced batch. `holds` takes membership
in `Choice.keys` and proves the particular named obligation.

The proof recovers structural equality from quantification over all
Boolean predicates. The singleton display contains exactly its
element. A nonempty set contains its chosen element. Both arguments
work for every completion of choice on empty sets. They require no
finiteness and make no prediction about which of several members a
backend chooses.

[Image](../../../Silmaril/Logic/Lem/Library/Collections/Client/Image.lean)
links the ordinary [comprehension][set-image] and the recursive
[Set_extra declaration][set-unbounded]. `image_iff` and `image_set`
identify the polymorphic export with direct image for arbitrary
pointed carriers, residual class inputs, functions and sets.
`holds` proves the original `Set_extra.lfp_empty` claim. The
comprehension contributes no member, so the first subset test
succeeds. The proof uses the existing loop completion theorem with
a one-test trace. It requires no global termination assumption.

Both clients check their reduced imports with `Standard.mathematical`.
Their `hol4_holds` and `isabelle_holds` transfer the selected source
sentences to the internal target theories with the linked interpretation
fixed. HOL4 also takes a family name supply. These proofs neither
discharge every claim of the complete modules nor certify a native
printer. In particular the HOL4 result in the next table concerns
a different interpretation of the unbounded operator.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Choice +Silmaril.Logic.Lem.Library.Collections.Client.Image'
```

[set-empty]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L65-L80
[choose-claims]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L20-L28
[set-image]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L513-L522

## Native fixed-point assertions

The [native replay](../../../tests/lem/library/collections/fixed_points.py)
reads the original auxiliary propositions for [Set][set-bounded]
and [Set_extra][set-unbounded]. It pins the source and generated
files, including the prover support libraries. It checks the list of
assertions, replaces the proof methods and audits the resulting closed
theorems for oracle dependencies. The HOL4 build adapts the flag setter
to the pinned API.

| Printed assertions | HOL4 | Isabelle2026 |
| --- | --- | --- |
| Eight bounded `Set.lfp_*`, including `lfp_termination` | Proved | Proved |
| `Set_extra.lfp_empty` | Open | Proved |
| `Set_extra.lfp_saturate_neg`, `lfp_saturate_mod` | Open | Refuted |

Despite its name, `lfp_termination` only tests inclusion after five
steps. The [Isabelle replacement][while-loop] tests whether the current
set is strictly contained in the seed, starting at that very seed.
Consequently neither saturation assertion holds.

HOL4 generates an equation with two premises. The relation on pairs
of transformers and sets must be well founded and must decrease on
**every** strict growth step for **every** transformer. On an infinite
carrier, choice gives a transformer that adds a fresh element to each
finite input. The family of pairs of that transformer with finite sets
is nonempty and has no minimal element. The replay proves
`wf_forces_finite` and instantiates the *actual* equation at the head
of each of the three printed assertions. In each case it proves there
is no relation satisfying the two premises. This rules out that route
to the equation even for the empty seed on natural numbers. It leaves
the truth of all three HOL4 assertions open.

These results concern the original printed terms. The separately
proved [source iteration laws][set-iteration] use the Standard model.
The [migration alias audit][alias-audit] covers finite HOL4 carriers
and the comparison with Isabelle. The replay does not identify either
external kernel with Standard.

Build `bin/lem` in the pinned checkout. Use the same
[prover versions and Word_Lib release](lem-lists.md) as the list replay.

```sh
HOLDIR=/path/to/HOL python3 -B tests/lem/library/collections/fixed_points.py /path/to/lem hol
python3 -B tests/lem/library/collections/fixed_points.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

[while-loop]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L436-L438
[set-iteration]: ../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Mathematical/Thms.lean
[alias-audit]: https://github.com/hiloopai/silmaril-lean/pull/11063

## Transitive closure through the source linker

[Client.Closure](../../../Silmaril/Logic/Lem/Library/Collections/Client/Closure.lean)
links both aliases, the complete [closure specification block][closure]
and a re-export. It shares Standard's class inventory and carriers.
The mathematical supply gives positive reachability. No foreign
values are supplied. `comparisons_unavailable` checks the signatures
and runtime absence of both comparison variants.

`linked_ok` certifies the source link. `applied` and `graph_eq` identify
the qualified export and its decoded graph at every type assignment
and dictionary prefix. `contains`, `transitive`, `least` and
`fixed_iff` prove the four [graph laws][closure-laws] for this import.
No finiteness or equality decision is required. For the two-edge
example the graph includes the composite edge and no others.
`Sets.closure_two` needs distinct endpoints to rule out a return
edge at the middle vertex.

The client uses class headers and the relation declarations only.
The graph laws are Lean statements about the imported operation.
The source predicates in the Lem claims, the assertions themselves
and the native representations remain separate obligations.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Closure'
```

[closure-laws]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L633-L641

## Choice and enumeration through the source linker

[Client.Enumeration](../../../Silmaril/Logic/Lem/Library/Collections/Client/Enumeration.lean)
links the external specifications of Set_extra and [Set.size][size]
with their warnings and target directives. It supplies the mathematical
collection meanings over the prepared Standard adapter. The four
fields of `Imports` parameterize results outside the specified domains.
There is no canonical traversal order.

* `choose_mem` requires a nonempty set. `choose_singleton` identifies
  the result on every singleton. `universal_eq` includes every element.
* `enumerates_iff` proves that the imported `toList` enumerates its input
  without repetitions exactly when the set is finite. On this domain
  `size_eq_length` holds for independent class arguments to both imports.
* `ordered_unique` identifies Isabelle's internal `toOrderedListBy`
  on finite sets for transitive, total and antisymmetric Boolean orders.
  `ordered_hol` returns exactly the supplied interpretation of `ARB`,
  even on finite sets. The [ordinary toOrderedList bodies][order]
  choose different operations. Those bodies and the source claims are
  outside this slice.

The kernel regressions specialize the actual exports to choice on
`{6}` and enumeration of `{6, 1, 2}` up to permutation. The proofs
apply to every provision of the four inputs. The classical
interpretations give no evaluator for infinite-set membership tests
or arbitrary equality.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Enumeration'
```

[size]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L183-L188

## Replaying the primitive declarations

[`Client.Primitives.required`](../../../Silmaril/Logic/Lem/Library/Collections/Client/Primitives.lean)
lists the eight parameters for the two mathematical profiles.
`required_iff` characterizes the list by the selected source and
representation sites. Pass `Primitives.imports i` to
`Carriers.mathematical`. `coverage` proves that only the type-only
comparisons and a lookup without a Maybe codec lack values.
The [HOL4 printer for Map.insert][update] has three operand holes.
`checkOperands` uses a kernel proof of that count to decide the
existing operand rule on the literal template. The printer still
checks the order of the formal arguments.

The [replay](../../../tests/lem/collection_sites.py) fetches the
[exact revision][collections-rev]. Its [selector](../../../tests/lem/library/Collections.lean)
parses all six modules and the Basic_classes and Maybe headers.
It checks which specifications lack selected bodies before consulting
the catalogue. It also checks the types and shapes of all selected
term printers, including those on ordinary definitions.

The generated Lean clients reparse the original declaration spans.
Dependencies supply class and type headers, with reduced imports.
Each client includes a single module's primitive signatures and
their selected printers. It checks installation jobs, canonical
resolution and final schemes for callable names. Type-only
signatures must be present and both runtime tables must be vacant at
their keys. The proofs quantify over the eight inputs. No comparison
or off-domain result is chosen by the test.

| Target | Callable specifications | Type-only specifications | Term printers checked |
| --- | ---: | ---: | ---: |
| HOL4 | 31 | 24 | 50 |
| Isabelle | 33 | 24 | 57 |

This checks the primitive interface through the combined source
linker. It excludes ordinary bodies, claims and native printer
equations. To repeat the check, optionally pass a local upstream
repository as the last argument.

```sh
python3 tests/lem/collection_sites.py
```

[update]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L71-L78
[collections-rev]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library

## Equality of partial maps

[Client.Equality](../../../Silmaril/Logic/Lem/Library/Collections/Client/Equality.lean)
links the [Set][set-eq] and [Map][map-eq] comparison blocks under
`Standard.linkSources` with certified full predicate quantification.
The original inline alternatives are present. Both targets select
`unsafe_structural_equality`. The two comparison-parameterized
specifications remain unavailable. The replay above checks the proof
literal against the pinned sources with reduced imports and blank
lines omitted.

`mapScheme_eq` and `mapExport_key` identify the resolved scheme and
canonical name. `map_applied` identifies the ordinary map body with
the [structural equality import][basic-eq] in the same development.
`mapEqual_iff` says that two partial maps compare equal exactly when
all optional lookups agree. Absence differs from a stored false.
`mapEqual_agree` permits independent dictionaries on the two
targets. `finiteMapEqual_iff` specializes the law to Mathlib Finmap
with decidable key equality.

The unrestricted law uses full quantification over Boolean predicates.
It gives no equality algorithm for infinite maps. This slice excludes
the class instances, the denotation of the ordinary set comparison
and the native equality implementations.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Equality'
```

[basic-eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L60
[map-eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L26-L32
[set-eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L48-L54

## Enumerating finite maps

[Client.Entries](../../../Silmaril/Logic/Lem/Library/Collections/Client/Entries.lean)
links the opaque type and the [Map_extra.toList specification][entries]
with its printers. The replay verifies the pinned declarations in
the proof literal. The mathematical supply shares the prepared
Standard carriers and classes. `primitive` identifies the effective
export by checking the primitive inclusion and the mapped reference
in the world immediately before installation.

* `enumerates_iff` characterizes finite domains by complete graph
  enumeration. `mem_iff`, `keys_nodup` and `length_eq` give the
  entries, uniqueness of each key and the domain cardinality.
* `lookup_eq` recovers each optional value by Lean list lookup.
  It needs a lawful Boolean comparison on keys. The Boolean client
  tests an absent key and a key bound to false.
* `perm` compares the lists up to permutation under independent
  class arguments and interpretations on finite domains.
  `infinite` identifies the supplied result outside that domain.

These proofs leave the native list order and external printers
unspecified. They apply to the imported operation in a source slice.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Entries'
```

[entries]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map_extra.lem#L64-L69

## Inexhaustive Set patterns

[Set declares two pattern heads][set-patterns]. The collection adapter
checks the family, its eliminator, the local signatures and the
selected inline singleton literal. It leaves the ordinary definition
to the source linker. `Declaration.family_preserves` proves that
registration leaves the runtime unchanged. A use must resolve to the
original key and have the family in scope.

[Standard's mathematical profile][standard-collections] supplies the
empty, insert and case operations in the preceding world.
[`Patterns.Kit`](../../../Silmaril/Logic/Lem/Library/Collections/Pattern/Defs.lean)
uses these same primitives. `test_empty` characterizes the empty
set. `test_singleton` says that a successful test with selected
element `x` is equivalent to membership exactly at `x`, for any
fallback element. `miss` covers every larger set, including infinite
ones. Neither head confers coverage. Standard uses these views in
its existing first-match checker. When earlier inference fails,
a later arm can suggest a result type only if the Core type
determines the tuple grouping. Every RHS is rechecked in its own
scope, including shadowed arms.

[`Client.SetPatterns`](../../../Silmaril/Logic/Lem/Library/Collections/Client/SetPatterns.lean)
proves the first three original assertions for each prover selection.
`observed` identifies the keys and their concrete results.
`holds` proves the sentence of any named obligation in that
development. The proof of nonemptiness requires no arithmetic law
about the converted numeral. This client uses reduced imports.

[Finite.Cases.decide?][case-checker] covers all eleven original
assertions in both Set and Set_extra. `dispatch_eq` identifies the
empty, singleton and other branches for **any** duplicate-free
enumeration. `test_eq` and `pick_eq` apply it to a checked display
after deduplication. On a singleton the selector is correct for
every fallback. No list ordering or choice of comparator is needed.

The reader matches each conditional, then follows only the selected
arm. It checks the set-case symbol in the collection basis, the
literal and offset tests in the pattern basis, the pair projections,
and any imported size and equality operations used for the result.
The collection basis now compares symbols by operation tag.
`Collections.symbolEq_iff` proves that success is exactly equality
at the given scheme. It does not inspect the supplied values.
Missing evidence or exhaustion of the search bound leaves the
assertion open. The [kernel examples][case-tests] check a parsed
pattern and show how repeated elements affect singleton dispatch.

[case-checker]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Cases/Thms.lean
[case-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Cases/Tests.lean

## HOL4 arbitrary ordered conversion

[Set_extra][set-compare] uses `toOrderedListBy` in the selected
`setCompareBy` body. HOL4 prints `ARB` at the **entire** function
type. The ordinary HOL4 `toOrderedList` separately sorts `toList`.
The default mathematical policy leaves the HOL4 primitive absent.

For an explicit interpretation, prepare the usual mathematical HOL4
batch and use `(Ordered.adapter p arb).hooks` with `linkFilesWith`
or `linkSourcesWith`. The installer changes only the missing local
specification. Standard still checks the printers and ordinary bodies.
[`Ordered.unchanged`, `preserves` and `installed`](../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Thms.lean)
recover the supplied operations after extension, including any
earlier choices. `agrees_iff` compares the decoded export and a
target function at each pointed carrier. They agree for all
comparators and input sets exactly when the target chooses that
same function.

[`Client.Arbitrary`](../../../Silmaril/Logic/Lem/Library/Collections/Client/Arbitrary.lean)
checks the original scheme, both printer directives and a re-export.
The HOL4 equation quantifies over the arbitrary function.
`loses_singleton` shows that even a finite set can lose a member.
[HOL4 declares `ARB` as a polymorphic constant][arb-pin].
At a given instance, repeated applications to equal arguments agree.
The empty supply used in the corpus enumerates exactly the empty set
and makes every `setCompareBy` return `EQUAL`. A different choice may
duplicate elements or return nonmembers. `compare_possible` realizes
each of the three outcomes on any fixed pair of unequal characteristic
functions by varying the interpretation. This is a local model result.
It does not assign independent choices to occurrences of the same
constant or construct a model of the whole HOL4 library.

### Finite ordered conversion and its consumers

Import [Ordered.Finite.Thms][ordered-finite] and use
`(Ordered.adapter p Ordered.finite).hooks` to opt in. This
noncomputable function merge-sorts a duplicate-free enumeration
on every finite input and returns `[]` on infinite inputs.
Other slots and corpus defaults are unchanged.

| Site | Printed operation | Agreement on finite sets |
| --- | --- | --- |
| HOL4 `toOrderedListBy` in `setCompareBy` | `ARB` applied to the strict test and the set | For a lawful order, `finite_agrees_iff` characterizes agreement by exact membership, distinctness and sortedness of the chosen list. HOL4 imposes none of these laws. |
| HOL4 ordinary `toOrderedList` | `QSORT (<=) (SET_TO_LIST s)` | `ordinary` identifies both quicksort and the source insertion sort on any enumeration under the weak order laws. The `ARB` at the ordered-function type is irrelevant here. |
| Isabelle ordinary conversion and comparison | [`ordered_list_of_set`][isa-ordered] with `<=` and the strict test respectively | `candidates_singleton` identifies the native choice with `Sets.ordered` under the order laws. |

The order hypothesis permits a predicate that agrees **off the diagonal**
with a total, transitive, antisymmetric relation. For a three-way
comparator, `Std.TransCmp` (orientation and transitivity) and
`Std.LawfulEqCmp` (equality recognition) suffice.
`finite_compare_candidates` identifies the comparison for any two
native candidate lists. Equality detection alone needs only
`Std.LawfulEqCmp` and finiteness of both sets. Orientation and
transitivity lift through any fixed conversion, even the empty one.

The original Isabelle operation chooses from the insertion sorts
of **all** distinct enumerations. Finiteness ensures exact membership
and distinctness for every comparator. On infinite sets the candidate
set is empty, so the native function always returns `set_choose {}`
at that list type. There is a further limit even for finite sets.
Constant false reverses an enumeration and constant true preserves it.
Their candidate sets coincide, hence so do the two native choices.
Lean's two merge sorts disagree on the two Booleans.
`no_uniform_choice` rules out global agreement of Standard's model
with the native function over unrestricted comparators.

[Consumer.validate?][ordered-consumer] checks the saved `setCompareBy`
body, its operand order and the [specific Eq ordering instance][ord-eq].
`Checked.run` uses the actual list function, the LT constructor and
structural equality in the final world. `Checked.strict` needs an
injective encoding of the three tags sending LT to that constructor.
`Checked.hol` and `Checked.isabelle` recover the operands from a
checked installation job, with finiteness required for Isabelle.
Under the comparator and tag hypotheses, `Checked.isabelle_candidates`
substitutes any two lists admitted by the native choice rule.
[Lex.check?][ordered-lex] checks the complete stored
[List.lexicographicCompareBy][lex-rows] fold, including the recursive
arguments and the nominal tests. Pass it the result of
`Standard.VerifiedTargets.Emitted.Order.inputs?` for Standard or
`Lex.holInputs?` for the opt-in HOL4 policy. The latter recovers
the installed variant through `Prepared.datatypeDecl`, which retains
the exclusions for scalar and machine-word declarations.

In a world with rules enabled, `Lex.Checked.run` identifies the result
on every pair of lists with `List.compareLex` via the original
three-constructor equivalence `Lex.labels`. No order law is needed.
`compatible_iff` shows that agreement on all lists is equivalent to
pointwise agreement of the actual element comparator. Singletons
witness necessity. `occurrence` and `atSet` cover arbitrary type
substitutions of the canonical symbols, including under further binders.

With a checked consumer and ordered import job, `Lex.Checked.hol`
uses the actual arbitrary function. `hol_empty` refutes equality
detection on every distinct pair for the empty choice. Under
`Std.LawfulEqCmp`, `hol_eq` characterizes ties by equality of the
two chosen lists. `hol_enumerates` needs valid enumerations only at
those two operands. `hol_finite` and `isabelle_eq` give equality
detection for two finite sets in the corresponding interpretations.
`candidates` also needs `Std.TransCmp` to identify the native
Isabelle choice. The original Set files contain no direct
`setCompareBy` claim. These equations alone do not discharge
ordinary `toOrderedList` assertions.

The [selected method checker][selected-methods] goes one step further.
`Enumeration.selected?` checks the body of `Set_extra.setCompare`,
including the projection from the actual five-field Ord dictionary.
`selected_occurrence` retains arbitrary substitutions and both implicit
arguments. For the finite interpretation,
[`hol_compatible_iff` and `isabelle_compatible_iff`][selected-agreement]
identify agreement on **all finite sets** with agreement of the first
field on **all elements**. Even a comparator without order laws can
be distinguished on singleton sets. The HOL4 result requires the finite
function at this carrier.

`hol_agreement` and `isabelle_agreement` relate the selected result
to the ordinary ordered lists of both operands. They require finiteness,
`Std.TransCmp`, `Std.LawfulEqCmp` and a `Coherent` dictionary whose
first and third fields give the named comparison and its weak order.
HOL4 also requires agreement with the finite choice on the two actual
applications. [`finite_agrees_iff`][choice-criterion] reduces this last
condition to sorted, duplicate-free enumeration. The natural dictionary
checker follows the selected projections and saved aliases. It checks
the complete `genericCompare` branch order, the imported less-than and
less-or-equal operations and the equality test. An undefined default
comparison supplies none of these guarantees.

[`comparisonSite?`][named-compare] returns an equivalence for a named
natural-set comparison against an original constructor. `tagAt_hol`
retains the actual choice. `canonical_compare` and `tagAt_isabelle`
reduce the finite case to lexicographic comparison of sorted distinct
values. The `enumeration` replay adds a separate client comparing
`{6,1,2}` to `{1,3}`. Its LT assertion holds for finite HOL4 and
Isabelle and is false for the empty HOL4 choice. This client does
not count toward the original claims.

[selected-methods]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Enumeration/Methods.lean
[selected-agreement]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Enumeration/Agreement.lean
[choice-criterion]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Finite/Thms.lean
[named-compare]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Enumeration/Comparison.lean

The [kernel tests][ordered-tests] exercise shared-prefix comparisons
and the linked consumer on the empty set and a singleton. Mutations
check an operand swap, a changed continuation, a wrong constructor
result and a reordered datatype. The [import tests][ordered-examples]
also check both saved import bodies and the answer `[1,2,6]`.

The [native replay][ordered-replay] checks the same source and
generated-file hashes as the fixed-point replay. It audits the three
printed assertions, `setCompare`'s delegation to `setCompareBy`,
the equality criterion and the comparison of `{6,1,2}` with `{1,3}`.
The last comparison in HOL4 assumes the whole function is the displayed
finite quicksort using the reflexive closure of the strict test.
In Isabelle the comparison uses the native choice without that premise.
These are separate kernel proofs for the pinned outputs. The Lean
tests use reduced imports. The two complete-root checks inspect the
saved body without evaluating noncomputable operations.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Tests +Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Tests'
python3 -B tests/lem/collection_roots.py /path/to/lem --check Set_extra_arb Set_extra_isa enumeration
HOLDIR=/path/to/HOL python3 -B tests/lem/library/collections/ordered.py /path/to/lem hol
python3 -B tests/lem/library/collections/ordered.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

[arb-pin]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/bool/boolScript.sml#L245
[isa-ordered]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L722-L723
[ord-eq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L132-L140
[ordered-finite]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Finite/Thms.lean
[ordered-lex]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Lex/Thms.lean
[lex-rows]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L113-L130
[ordered-consumer]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Consumer/Defs.lean
[ordered-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Consumer/Tests.lean
[ordered-examples]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Finite/Tests.lean
[ordered-replay]: ../../../tests/lem/library/collections/ordered.py

## Inclusion and membership of the universal set

[Client.SetClaims](../../../Silmaril/Logic/Lem/Library/Collections/Client/SetClaims.lean)
parses the selected subset and membership declarations with their
printers, the warning on universal sets and six original claims.
It uses the shared mathematical Standard profile on both targets.
The declaration replay checks the literal against the pin. The
imports are reduced.

* [Set.isSubsetOf_refl and isProperSubsetOf_irrefl][set-inclusion]
  hold for both selections. Each has one type parameter, a hidden
  SetType argument and an arbitrary set. The native statements use
  inclusion and strict inclusion of the decoded sets. The proof
  checks the original Boolean negation at false.
* [Set.isProperSubsetOf_def][set-inclusion] holds for both.
  The checked context includes two sets of the same element
  type. The proof uses the original conjunction, equivalence
  and negation to express strict inclusion as inclusion in one
  direction and failure of inclusion in the other.
* [Set_extra.in_univ_0, in_univ_1 and in_univ_thm][univ-claims]
  hold for HOL4. The first two sentences have no binders. The last
  ranges over a pointed type, a SetType input and an element.
  Membership reduces to true even without an equation for the
  numeral conversion. Isabelle selects none of these three sites.

`linked_ok` relates this development to `Standard.linkSources`.
`proved` checks every selected key, line in the slice, binder count
and proposition in its declaration frame. `lookup_eq` gives the
exact final-frame lookup, including absence. `goal` and `holds`
give a named proof for each selected key. `hol4_holds` and
`isabelle_holds` transport those sentences to the corresponding
internal institutions with the linked interpretation fixed. The
HOL4 statement quantifies over the family name supply.
No finite carrier, decidable equality or external prover equation
is required. Reusing a result in a new development requires
checking its statement there.

[set-inclusion]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L393-L426
[univ-claims]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L68-L76

## Quantification in the Map source and its printers

The ordinary [Map.all][map-quant] body requires **both** the predicate
and a successful lookup at every key and value. The [HOL4][fevery]
and [Isabelle][map-all-isa] printers quantify over entries.
The source defines `any` as negated `all` on the negated predicate.
The Isabelle printer uses an existential over entries.

[Map.Quantification.Thms](../../../Silmaril/Logic/Lem/Library/Collections/Map/Quantification/Thms.lean)
compares the two readings on a partial function with value equality
interpreted as identity.

* `allPairs_iff` requires the entrywise property and the full
  Cartesian product as graph. `anyPair_iff` allows any missing
  pair as an alternative to a satisfying entry.
* `all_agrees_iff` and `any_agrees_iff` independently characterize
  agreement for **every** predicate by fullness of the graph.
  With inhabited key and value types, `graph_univ_iff` reduces
  fullness to a total map and a subsingleton value type.
* For a nonempty key type and two distinct possible values,
  unrestricted `all` is always false and unrestricted `any`
  always true. This holds even for total maps.

[The finite examples](../../../Silmaril/Logic/Lem/Library/Collections/Map/Quantification/Tests.lean)
use the original updates at 16 and 36. `graph_two` justifies the
two-entry interpretation for any distinct keys. `entries_test`
proves all eight mathematical assertions with the entrywise
operators. `pairs_test` gives the truth values in source order.
The failing assertions under unrestricted quantification are
`any_1`, `any_3`, `all_0` and `all_2`.

[Client.MapClaims](../../../Silmaril/Logic/Lem/Library/Collections/Client/MapClaims.lean)
checks the ordinary definition, both printer directives and the
original `all_0` and `all_2` assertions with reduced imports. The mathematical
Standard link succeeds for each target. `refuted` proves the
closed Boolean result false. `not_holds` refutes the exact named
obligation. `hol4_refuted` and `isabelle_refuted` show that the
corresponding internal theory does not entail that translated
sentence from the empty set of premises. These theories fix
the linked interpretation. This result says nothing against
the entrywise foreign operators.

The [proof](../../../Silmaril/Proofs/Logic/Lem/Library/Collections/Client/MapClaims.lean)
uses key zero and the Boolean argument `bad`. False refutes
`all_0` and true refutes `all_2`. It checks the original Boolean
conjunction for every possible second operand. A local tactic
extracts the universal predicates and constructs the counterexample
proof. The kernel checks conversion to the entire claim. No lookup,
dictionary or numeral equation is assumed. The [signed checker](#all-map-and-map_extra-obligations)
also covers the other six assertions.

[Client.MapEmpty](../../../Silmaril/Logic/Lem/Library/Collections/Client/MapEmpty.lean)
discharges the original [member_empty][map-empty] from its ordinary
definition via domain membership. Both selections keep two type
parameters, three residual dictionary inputs and one key.
Empty membership reduces to false independently of those inputs.

The [target translation](#preserving-the-ordinary-map-quantifiers-in-hol)
uses these laws for checked polymorphic definitions and typed assertions.
The HOL4 finite-map correspondence requires a finite domain.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.SetClaims +Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.MapClaims +Silmaril.Logic.Lem.Library.Collections.Client.MapEmpty'
```

[map-empty]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L214-L225
[map-quant]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L232-L253
[fevery]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/finite_maps/finite_mapScript.sml#L1310-L1334
[map-all-isa]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/Lem.thy#L66-L72

## Original roots and remaining claims

The [collection replay](../../../tests/lem/collection_roots.py) reads
each unmodified [pinned module][collections-rev] and its recursive
imports. The [shared checking profile][logical-replay] is proved equal
to `Standard.mathematical`. The replay compares selected claim kinds,
keys and spans with linked obligations, checks the collection schemes
and vacancies throughout the imports, and requires separated exports.
It never evaluates the classical collection operators.

| Root | Files | HOL4 root claims | Isabelle root claims | Total obligations, HOL4 / Isabelle |
| --- | ---: | ---: | ---: | ---: |
| Set_helpers | 6 | 0 | 0 | 425 / 425 |
| Set | 9 | 89 | 89 | 698 / 698 |
| Map | 10 | 41 | 41 | 739 / 739 |
| Map_extra | 12 | 2 | 2 | 741 / 741 |
| Relation | 10 | 137 | 137 | 835 / 835 |
| Set_extra | 11 | 18 with explicit ARB | 15 | 743 / 740 |

The default HOL4 link of Set_extra diagnoses the missing
`Set_extra.toOrderedListBy` interpretation at line 106. The
`Set_extra_arb` replay makes the empty-list counterexample above
an explicit parameter. `Set_extra_isa` uses the unmodified profile.
The other five roots use that profile on both selections.
The table counts obligations, including unproved and false claims.

### All Map and Map_extra obligations

On each selection the [intact replay][map-client] finds **37 true and
four false Map sentences, and two true Map_extra sentences**.
The Map_extra run checks the 41 inherited Map sentences again in the
extended world. No Map or Map_extra key remains undecided. This count
excludes obligations of other imported modules.

The following inventory uses the original [Map][map-source] and
[Map_extra][map-extra-source] names. Ranges include both endpoints.
Only the second row contains polymorphic lemmas. All other sites are
closed assertions.

| Operation | Proved on both selections | Refuted on both |
| --- | --- | --- |
| Update and emptiness | `insert_equal_singleton`, `commutative_insert_1`, `commutative_insert_2`, `empty_null` | |
| Lookup and membership laws | `lookup_empty`, `lookup_insert`, `member_empty`, `member_insert` | |
| Lookup and membership examples | `lookup_insert_1`–`3`, `lookup_empty_0`, `find_insert_0`, `member_insert_1`–`3` | |
| Lists and finite sets | `fromList_0`–`1`, `toSet_0`–`2`, `domain_0`–`2`, `range_0`–`2` | |
| Quantification | `any_0`, `any_2`, `all_1`, `all_3` | `any_1`, `any_3`, `all_0`, `all_2` |
| Deletion, image and size | `delete_insert_1`–`2`, `delete_delete`, `map_0`, `empty_size`, `singleton_size` | |
| Map_extra | `find_insert_1`, `find_insert_2` | |

Given a successful Standard link, [`Client.Schemas.Maps.check d linked`][map-check]
returns a function from qualified keys to optional [certificates][map-certificate].
Each certificate contains the actual named lookup and proves
`goal.Holds ↔ result = true`. `Certificate.atOrigin` gives the same
equivalence at the declaration's world. `Certificate.hol4` (with a
family name supply) and `Certificate.isabelle` characterize entailment
with empty premises under the fixed internal interpretations. A negative
sign refutes the source sentence and rules out entailment in those
theories. A missing certificate conveys no truth value.

* The checker obtains pointwise equations from the collection installation
  jobs. It unfolds only agreeing saved bodies and compares the complete
  typed sentence, including residual inputs and type arguments, after
  beta contraction. Names select obligations. They supply no truth rule.
* [Polymorphic proofs][map-poly] quantify over both types, all maps,
  keys, values and dictionary inputs. The checker verifies the actual
  equality projection or full structural test. No law of an arbitrary
  residual comparison dictionary is assumed. Lookup and pattern matching
  require the same [allocated Maybe group][map-codec] for the codec,
  constructors, recognizer and selector.
* [Finite observations][map-finite] commute with updates and erasures.
  Equality of finite maps reflects equality of their lookup functions.
  The checked List left fold gives later pairs priority. The
  [original printers][map-from-list] specify HOL4 `FUPDATE_LIST FEMPTY l`
  and Isabelle `Map.map_of (reverse l)`. This duplicate-key test is
  distinct from the opposite biases of the [two unions](#finite-maps-and-the-two-unions).
  HOL4's ordinary `delete` swaps operands of `deleteSwap`. Isabelle
  installs `delete` directly. Size uses only provably finite domains.
* [The counterexample][map-counterexample] specializes the two
  unrestricted quantifiers at key zero and a Boolean falsifying the
  first conjunct, independently of the second. Outer negations give
  all eight signs. [Entrywise tests](#quantification-in-the-map-source-and-its-printers)
  have different results. These certificates do not validate emitted
  native terms.
* `Map.find_insert_0` tests `lookup`. Both Map_extra tests take the
  successful branch of the saved `find` body. The unselected failure
  branch stays in the typed comparison. Missing-key behavior and a
  general equation with `FAPPLY` or `map_find` remain unspecified here.

The default search tries numeral candidates 0 through 42 against the
installed scalar terms. The caller may supply another list. The map
and list readers allow 12 steps each. Unsupported syntax, failed
comparison and exhausted search never yield a refutation.
The regression removes numeral evidence and tries a valid lookup
certificate at a different lookup sentence.

The kernel checks the compositional proofs. The four intact links,
lookups and acceptance results above run in the Lean interpreter.
The interpreter's success is not a kernel proof of success on the
complete literal files. No classical collection operation is executed
and no compiler result is used as a proof.

The separate [kernel replay][map-batches] extracts the original
assertions and lemmas from the same pin, keeping the relevant
definitions and signatures with reduced imports. The commented-out
examples for `Map_extra.fromSet` and `fold` are outside the inventory.
The script proposes keys, signs and numeral candidates. For each
batch and both selections [`linked_ok`, `inventory`, `signs` and
`certified`][map-replay] prove the Standard source link, the exact
ordered inventory, the signed results and the existence of a
certificate for every row. These proofs cover the literal batches.
They do not identify a reduced world with an intact world.

The [replay helpers][map-helpers] put the carrier equality inside
the evidence for scalar symbols. This allows the kernel to compare
numeral payloads and the string literal in the unselected failure
branch of `find`. When the class adapter infers `bool -> bool`, the
helpers pass the literal pair of Boolean types to the operand check.
This avoids repeatedly reducing the outer negation's type inference
inside the nested updates of `commutative_insert_2`. They prove
equality with the original Standard hooks on **all** inputs before
substituting them. The replay audits the transitive axioms of linking,
coverage and target transfer.

```sh
python3 -B tests/lem/collection_roots.py --check Map Map_extra --jobs 2
LEAN_NUM_THREADS=3 python3 -B tests/lem/map_claims.py
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Thms'
```

The kernel command runs 14 batches, one at a time. The script checks
that the batches partition the 43 active keys. The `update`, `commute`
and `image` groups run separately to limit peak memory during conversion.
Use `--group laws find` for just the four polymorphic lemmas and the
two Map_extra claims.
Both scripts accept the path to a local Lem Git repository.

[map-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem
[map-extra-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map_extra.lem#L17-L26
[map-from-list]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L146-L156
[map-client]: ../../../tests/lem/library/CollectionRoots.lean
[map-batches]: ../../../tests/lem/map_claims.py
[map-replay]: ../../../tests/lem/library/collections/MapReplay.lean
[map-helpers]: ../../../tests/lem/library/collections/MapCertificates.lean
[map-check]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Thms.lean
[map-certificate]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Certificate.lean
[map-poly]: ../../../Silmaril/Proofs/Logic/Lem/Library/Collections/Client/Schemas/Maps/Polymorphic.lean
[map-codec]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lookup.lean
[map-finite]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Finite.lean
[map-counterexample]: ../../../Silmaril/Proofs/Logic/Lem/Library/Collections/Client/Schemas/Maps/Expressions.lean

### Preserving the ordinary Map quantifiers in HOL

[Maps.Lowering][lowering] provides an opt-in translation. On the
[original eight assertions][map-quant] the choice of translation matters.

| Assertions | Ordinary definitions | Entrywise replacements | Derived terms |
| --- | --- | --- | --- |
| `any_0`, `any_2`, `all_1`, `all_3` | true | true | true |
| `any_1`, `any_3`, `all_0`, `all_2` | false | true | false |

[Definitions][lower-defs] are obtained by `definitions? d linked ready`
from a successful link with collection support. The checker resolves
both polymorphic symbols, verifies the saved use of `all` by inline
`any`, then checks the universal binders, lookup, allocated Maybe
constructors and structural comparison in the expanded bodies.
`Definition.law` quantifies over both type parameters, every residual
dictionary, predicate and map. The verified method compares Maybes by
identity. A different comparison needs its own proof.

[Printer inspection][lower-printers] checks the selected map type,
empty, update, graph and quantifier directives. In HOL4 the lexical
operand of `FEVERY` resolves to [Tuple.uncurry][lower-uncurry]. Its
saved body and `UNCURRY` directive are checked. There is no separate
HOL4 `any` override. In Isabelle, [map_all and map_any][map-all-isa]
are input abbreviations for bounded quantification over
[map_to_set][lower-isa-graph]. Printer recognition alone grants no
semantic equation.

[Native.lower][lower-term] takes a ground instance, target
(`false` for HOL4, `true` for Isabelle), reading and quantifier.
It constructs a closed curried term. The `.entrywise` reading
uses `FEVERY` and its negated dual, or `Ball` and `Bex` on the graph.
The `.corrected` reading tests the characteristic function of the
graph for equality with the constantly true predicate. It implements

* `all` by entrywise universal quantification **and** a full graph.
* `any` by entrywise existential quantification **or** a missing pair.

This extra test is a derived mathematical translation. No upstream
printer or Standard default has changed. [Native.operator_eq][lower-eval]
identifies the entire corrected function with the linked operator on
represented maps. `replacement_iff` characterizes agreement of the
entrywise function for every predicate on a fixed map by fullness of
its graph. [Native.hol4_lower and isa_lower][lower-targets] give the
function denotation in target coordinates, including higher-order uses.
The source type assignment uses the target key and value carriers.
Isabelle can use the partial function directly. HOL4 can represent
exactly the maps with finite domain by a unique finite table, given
decidable key equality. The graph and quantifier proofs require no
enumeration algorithm. `graph_image` and `fevery` relate the graph to
[FMAP_TO_SET][lower-hol-graph] and [FEVERY_DEF][fevery] for any application
function correct on the domain. Its off-domain values are immaterial.

[Lowering.pair?][lower-reader] recovers the actual operator, both
negations, dictionaries and the ordered writes at 16 and 36. It checks
the complete typed sentence against the reconstructed application
before unfolding the operators. `Paired.certificate` gives the signed
ordinary result. `Native.read?` compares a proposed scoped operation
tree with the entire typed lowering. Failure gives no verdict.
The reader for these eight assertions is narrower than the reusable
operator translation.

#### Room satisfaction and its limits

* `Paired.corridor` and `Paired.extension` preserve the sign in every
  model reducing to the adapted development, whose sole admitted
  interpretation is its runtime. This covers the ordinary internal
  comorphisms. The signed certificates also characterize entailment.
* [HOL4 declaration checks][lower-vocab] require `finite_map$fmap`
  and the typed instances of `FEMPTY`, `FUPDATE`, `FEVERY`,
  `FMAP_TO_SET`, pair construction, uncurrying, zero and successor.
  `aligned_of_closed` needs their closed values in standard type
  families. Boolean connectives and equality are derived internally.
  `available` and `consistent` witness a separated signature and a
  joint kernel model. In Isabelle the shared positional import table
  uses characteristic predicates and partial functions.
  `isa_canonical` and `isa_expanded` supply a representing model,
  including after signature extension.
* `Paired.hol4_iff` and `isa_iff` characterize satisfaction
  agreement at the original typed sentence by equality of the two
  computed signs, in any extension with the stated primitive
  alignment or representing reduct. For `.corrected` this equality
  is reflexive. For a discrepant row, `hol4_separates` and
  `isa_separates` exclude **every** admitted source reduct.
  `hol4_no_map` and `isa_no_map` use the model witnesses to exclude
  a satisfaction-preserving sentence translation and reduct sending
  this goal to its entrywise image. No expansivity or equation about
  the truth of a claim is assumed.

[The kernel replay][lower-replay] checks the directives, both operator
laws, independent operand proposals and both signs for all eight
original sentences with reduced imports. It checks both successful and
rejected readbacks and audits transitive axioms. The intact regression
also rejects an altered update and a lookup in place of a quantifier.
The limits on intact-file evaluation above still apply. The target
results concern internal HOL rooms with explicit primitive meanings.
The scoped reader does not parse external prover output. Isabelle
abbreviation names label operations in the table. No identity with an
external kernel constant or validation of an entire imported theory
follows from those labels. An external artifact check would also need
a finite-map type tag in the common field decoder and evidence for the
expanded Isabelle abbreviations.

```sh
LEAN_NUM_THREADS=3 python3 -B tests/lem/map_claims.py --group quantifiers
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Thms'
```

[lowering]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Thms.lean
[lower-defs]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Source.lean
[lower-printers]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Printers.lean
[lower-uncurry]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem#L62-L66
[lower-isa-graph]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L407-L419
[lower-hol-graph]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/hol-lib/lemScript.sml#L183-L207
[lower-term]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Native.lean
[lower-eval]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Eval.lean
[lower-reader]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Readback.lean
[lower-vocab]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Vocabulary.lean
[lower-targets]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Lowering/Targets.lean
[lower-replay]: ../../../tests/lem/library/collections/MapLowering.lean

### Proofs that apply to intact imports

The [Set and Set_extra checkers][schemas] take a linked development and evidence
that collection imports survive linking. `Client.Schemas.standard`
and `ordered` provide that evidence for the two policies. The latter
works for every choice of the arbitrary function. The replay requires
the following certificates wherever the indicated module is tested.

| Module | Both selections | HOL4 only |
| --- | --- | --- |
| Set | `isSubsetOf_refl`, `isProperSubsetOf_irrefl`, `isProperSubsetOf_def`, `union_in`, `intersection_in`, `difference_in`, `in_1`, `in_4`, `isSubsetOf_1` through `isSubsetOf_3` | |
| Set | `empty_0` through `empty_3`, `union_1`, `insert_1` through `insert_3`, `fromList_1` through `fromList_3` | |
| Set_extra | `choose_0` through `choose_3` | `in_univ_thm`, `in_univ_0`, `in_univ_1` |

`Schemas.prove?` recognizes the polymorphic laws. It interprets each
installed operation at its declared scheme and the Boolean connectives
through the world's Data inclusion. The proofs use characteristic
predicates on arbitrary pointed carriers. They require neither
finiteness nor a comparison algorithm.

`Schemas.Literals.prove?` checks closed statements. Pass the nominal
set codec from `Literals.codec`, a rule kind and the qualified key.
Positive membership and inclusion of natural number displays follow
from syntactic occurrences of the elements. They allow permutations
and repetition. Choice requires a nonempty display and membership in
that same display. Its proof works for every interpretation of choice
on the empty set. Universal membership allows any closed element type.
None of these rules evaluates a numeral or assumes distinct values.

[Equations.prove?][schema-equations] handles the second Set row and
the three singleton-choice equations. It checks the source comparator
at the actual type, including the dictionary arguments. The existing
[equality checker][ranked-equality] follows at most six steps through
saved definitions and projections to a certified full Leibniz test.
A different correct comparator can fail this check. Empty sets may
have any closed element type. For natural number displays the
predicates for union, insertion and list conversion have the members
of the concatenated, extended or original list, respectively. Checking
syntactic inclusion both ways proves equality by extensionality
without evaluating the terms. Choice from a singleton returns its
only member. The [kernel client][equation-tests] rejects a comparator
that always returns true, an alias for the same element and a choice
from the empty set.

[Enumeration][enum-claims] also proves the five [size assertions][size-orig]
when the root is Set or Set_extra, and the six [conversion assertions][lists-orig]
in Set_extra.
Pass its `sizeRule?`, `unorderedRule?` or `orderedRule?` to
`Schemas.certify?`. The numeral reader checks both the selected
conversion and the scalar payload against candidate natural values.
Size counts distinct elements. The unordered rule checks that every
permutation of the distinct values is allowed, including all six in
`toList_1`. For multi-element inputs it checks the number of alternatives
before constructing permutations. For list equations it checks the
saved `listEqualBy` and the actual element equality.

[`hol?` and `isabelle?`][enum-bodies] recover the two ordinary
`toOrderedList` definitions. HOL4 sorts an arbitrary valid enumeration
using the checked insertion sort. This path is independent of ARB.
Isabelle calls the ordered import with the weak order. `ordered_eq`
uses only the weak field, the displayed permutation and sortedness.
The replay additionally insists on the compatible comparison field.
The separate seven-file slice changes each field independently,
exchanges two output elements, duplicates a permutation and counts
a repeated input twice. All five changes link but lose the certificate.

[enum-claims]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Enumeration/Thms.lean
[enum-bodies]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Enumeration/Conversions.lean
[size-orig]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L183-L194
[lists-orig]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L83-L119

[Finite.decide?][finite-checker] returns the exact named obligation,
a Boolean and a proof that the obligation holds if and only if the
Boolean is true. `Signed.atOrigin` gives the same equivalence for
the original typed sentence. `Signed.hol4` and `Signed.isabelle`
give it for entailment in the internal institutions of the adapted
development. This also applies to a link with an explicit HOL4
arbitrary supply. A missing result leaves the claim open. This checks
23 further Set assertions in both Set and Set_extra.

| Checked predicates | Original Set keys |
| --- | --- |
| Membership and its negation | `in_2`, `in_3`, `nin_1` through `nin_4` |
| Strict inclusion and binary set operations | `isProperSubsetOf_1` through `isProperSubsetOf_3`, `difference_1`, `intersection_1` |
| Emptiness and singletons | `null_1`, `null_2`, `singleton_1` through `singleton_4` |
| Restricted quantification and filtering | `any_0`, `any_1`, `all_0`, `all_1`, `filter_1`, `filter_2` |

The rule uses lists of verified natural values as membership tests.
It permits repetition. Set equality is two-way inclusion. The rule
matches the stored singleton, negative membership, quantifier and
filter bodies. It checks the actual scalar relation and bound inside a
threshold predicate. `quantified_spec` and `filter_spec` describe
the operations on arbitrary carriers. `quantified_toList` relates the
stored `any` and `all` to list tests on the actual imported
`toList` of a finite set. This finiteness hypothesis matters for
HOL4's [EXISTS and EVERY over SET_TO_LIST][set-any-all].
The checker handles a bounded selection of closed formulas and
comparisons. It does not decide arbitrary predicates on infinite sets.

[Finite.Laws.prove?][laws-checker] handles six polymorphic claims.
`filter_emp` and `filter_insert` follow by extensionality for every
predicate. `isSubsetOf_eq` and `isSubsetOf_def` relate inclusion to
equality and pointwise membership. The two [size lemmas][size-laws]
use exact size only on empty sets and singletons. None of the six
requires a finite element type. Ground comparison and numeral terms
are candidates. The checker lifts them back under the original
binders and compares the complete polymorphic sentence.
For set equality it checks the selected factory and its projections.
The original [equality directives][equal-printers] can inline the
structural test into `Set.setEqual`. `Choice.method?` accepts this
form only after an expansion justified by the saved definitions.
The [specialized Boolean dictionary][equal-bool] selects equivalence.
`Laws.boolEquality?` follows the projections and verifies that
method on every Boolean pair.

[Finite.Choice.prove?][choice-checker] certifies the polymorphic
`choose_sing` and `choose_in` laws. The first checks the inline
equality and the full predicate quantifier. The second also checks
`Set.null`, the actual Eq factory it uses, and `Set.setEqual`.
The argument of `choose` is nonempty whenever its value matters.
No ordering, finiteness or choice on an empty set is assumed.

The [kernel examples][finite-tests] check singleton choice on both
selections and refute strict inclusion of the empty set in itself.
The latter refutation transfers to the internal HOL4 theory. The
seven-file mutation replay refutes three altered statements and
refuses to certify seven altered definitions or statements. For
example, redirecting the selected `>` field to `natLess` makes
`any_1` false. Changing the definition of `null` causes rejection
of the `choose_in` template without declaring it false.

[finite-checker]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Thms.lean
[laws-checker]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Laws/Thms.lean
[equal-printers]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L78
[equal-bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L275-L278
[size-laws]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L196-L197
[choice-checker]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Choice/Thms.lean
[finite-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Tests.lean
[set-any-all]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L86-L106

[Finite.Comprehension.prove?][comp-laws] covers three polymorphic
lemmas. [Finite.Comprehension.decide?][comp-check] returns the same
signed result as the predicate checker for ten closed equations.

| Original definitions | Polymorphic lemmas | Closed assertions |
| --- | --- | --- |
| [Union of a family][big-site] | `bigunion_in` | `bigunion_0` through `bigunion_3` |
| [Image and union of images][image-sites] | | `map_1`, `map_2`, `bigunionmap_0`, `bigunionmap_1` |
| [Dependent and ordinary products][product-sites] | `Sigma_2`, `cross_by_sigma` | `Sigma_1`, `cross_1` |

`big_spec`, `image_spec`, `flattened_spec`, `sigma_spec` and
`cross_spec` describe the matched definitions in any linked world
with the set codec and full quantification. They hold for arbitrary
sets and functions, even with infinite carriers and noninjective
images. For example, `(x,y)` belongs to `sigma s f` exactly when
`x` belongs to `s` and `y` belongs to `f x`. `flattened_spec`
checks the call to `map` at a set-valued type and the call to
`bigunion` at the result element type. The two membership lemmas
also require the installed membership operation. The product rules
retain the arguments to the [pair-specific dictionary][pair-source].
`cross_by_sigma`
checks the constant function and the selected set equality factory.
None requires an ordering law or a choice of enumeration.

The closed checker reads nested displays and products, verifies the
scalar method and its operands under a lambda, and compares the
resulting lists by two-way inclusion. It uses no equality decision
on the nominal set carrier. The [kernel examples][comp-tests] check
`bigunion_in` and `Sigma_2` on both selections with reduced imports.
The five-file `comprehension` replay refutes four changed equations,
including one where the multiplication instance selects addition.
Changing a comprehension guard or a polymorphic conclusion instead
leaves the claim unrecognized.

[comp-laws]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Comprehension/Thms.lean
[comp-check]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Comprehension/Closed/Thms.lean
[pair-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L350-L352
[comp-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Comprehension/Tests.lean
[big-site]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L444-L459
[image-sites]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L513-L544
[product-sites]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L616-L650

[Finite.Iteration.check?][iteration-check] recovers the original
iteration symbol and kernel from the development's extension. It matches
the saved `Set.subset` alias, the open subset test and the union update,
checking the two installation jobs and their dictionary-lowered schemes.
It needs the collection import law `Schemas.Imports` and the set codec.
The matched body allows every dictionary, element carrier and
transformer, including non-monotone ones.

* `Checked.bounded_eq` identifies the fuelled result with iterated union.
* `trace_iff` and `domain_iff` identify the unbounded partial graph and
  its domain. `on_domain` gives the installed value there. `outside`
  gives the designated carrier point on divergence.
* `finite_growth` needs a finite set containing all newly added elements.
  The carrier and the seed can both be infinite.
* `returns_seed_iff` characterizes agreement with Isabelle's native
  replacement on the source domain. The first image must already
  be contained in the seed.

[Finite.Iteration.decide?][iteration-closed] applies those laws to
all [eight bounded][lfp-bound] and [three unbounded][lfp-unbound]
source assertions. It verifies the image body and the selected
scalar methods. [`number_import`][iteration-read] derives the
`Num.natMod` equation from the catalogue and actual job. This
additionally requires `CrossTarget.Scheduled.SpecPolicy`, which
holds for Standard and the HOL4 ordered-list supplement.
`Standard.Prepared.numberIn` needs delegation to Standard only
for the single numeric specification and publication.

`grow_spec` represents bounded image iteration by a list of
elements. The unbounded rule tests closure of the final list.
With three steps, doubling modulo five reaches all four nonzero
residues from one. With two steps the unbounded checker gives no
answer. The signed bounded assertion with fuel two and the same
right side is false. Negation needs one step. `lfp_termination`
checks only inclusion in the result after five additions of two.
That result also contains eleven. It does not stop there.

These results concern the linked recursive definitions on both
selections. The [native replay](#native-fixed-point-assertions)
separately refutes Isabelle's printed negation and modulo assertions.
The [kernel tests][iteration-tests] check that both kernels are
recognized in the reduced imports on each selection. The `iteration`
slice refutes three altered statements and refuses a reversed test,
a changed update, a different remainder method and an unstabilized image.

[iteration-check]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Iteration/Thms.lean
[iteration-closed]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Iteration/Closed/Thms.lean
[iteration-read]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Iteration/Closed/Read.lean
[iteration-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Iteration/Tests.lean
[lfp-bound]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L668-L687
[lfp-unbound]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L146-L158

[Finite.Split.variants?][split-laws] matches the two [split definitions][split-sites]
and the shared filter. It checks the membership job and uses `Schemas.Imports`
to recover its law. With rules enabled, `split_spec` works at every
type assignment and both dictionary arguments. The first set keeps
elements `x` for which the selected `(>) p x` is true. The second
uses `(<) p x`. `member_reverses` proves that `splitMember` exchanges
these two sets. Its middle result is true exactly for pivots in the
input set by `member_spec`. These laws require neither finiteness nor
an order on the element type.

`methods?` matches [pairLess and pairGreater][pair-less] at the
polymorphic scheme. `less_eq` and `greater_eq` recover the first
component's strict and weak comparisons and the second component's
strict comparison. With a partial order on the first carrier and
agreement of those three tests, `lex_iff` gives the lexicographic
relation. The second carrier needs only a relation.

[Split.decide?][split-closed] reads each field actually used in
`split_simple`. It checks the natural-number methods, the equality
test for pairs of sets, the pivot and the three displays. For pivot
`(3,0)` the first set contains `(1,0)` and `(2,0)`, the second
`(4,0)` through `(6,0)`. Replacing `(4,0)` with `(3,1)` on both
sides also succeeds. Replacing it with the pivot, or binding `(>)`
to `pairLess`, gives a refutation. Changing the filter order,
pair comparison body or natural weak method leaves the split
unrecognized. Reordering `splitMember` breaks the paired check.
The [kernel tests][split-tests] match both polymorphic comparisons,
both splits and membership on reduced links for both selections.

[split-laws]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Split/Thms.lean
[split-closed]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Split/Closed.lean
[split-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Finite/Split/Tests.lean
[split-sites]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L374-L384
[pair-less]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L336-L348

All the named checkers compare the parameter count, every binder type and the
complete body after beta contraction, including the global symbols
and their type arguments. The [literal reader][schema-literals] only
suggests inputs. Its result alone confers no proof. Missing symbols
and unsupported syntax cause rejection. In particular, ordinary
Boolean calls can remain unexpanded in slices without the Boolean
printer directives.

A successful `Certificate` contains the exact named obligation and
a proof of its universal closure. `Shallow.NamedObligation.origin`
identifies the selected source declaration. `Development.obligation_origin`
recovers truth at its original world. `hol4_holds` and `isabelle_holds`
transfer any such certificate into the respective internal institution
with the linked model fixed. HOL4 requires a family name supply.
Neither theorem asserts agreement with a printed external implementation.

### Check an entire Set module

[SetModule.read?][module-read] selects the rules above, using names
only to guide the search. For a Standard link `d`, use the
[reduced kernel example][module-tests] for `Set`. The reader takes
a component for the primitive basis, `Schemas.Imports` for the
collection jobs, `CrossTarget.Scheduled.SpecPolicy` for numeric
specifications and the final carrier table. The ordinary
`toOrderedList` claims in `Set_extra` also need the checked
ordering constructors and conversion. The [intact replay][root-replay]
obtains these from the Standard Isabelle link or the supplemented
HOL4 link. The default search uses numeral hints 0 through 24, fuel
16 for patterns and three image steps for unbounded iteration.

[SetModule.verify][module-verify] takes a development, a reader and
an exact module path such as `["Set"]`. It rejects an empty selection.
It walks every linked goal at that path and compares its whole
typed sentence to the one proved by the named lookup, even if a key
repeats. A refutation, a failed match or a missing result stops the
check at the source span. Other modules, including nested modules,
are outside the selection.

`Verified.atSource` recovers the corresponding obligation and its
truth in the declaration world for any selected original claim.
`Verified.hol4` and `Verified.isabelle` give entailment for each
occurrence with the linked interpretation fixed. `Verified.certificate`
recovers an individual named proof. Dependencies can contain other
obligations, so checking these two paths does not establish that
every claim in the import closure holds.

[module-read]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/SetModule/Defs.lean
[module-verify]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/SetModule/Thms.lean
[module-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/SetModule/Tests.lean
[root-replay]: ../../../tests/lem/library/CollectionRoots.lean

The replay checks that replacing a body with false or exchanging
union and intersection breaks the match. The [kernel tests][schema-tests]
use the reduced SetClaims batch and an additional source client.
In the intact Set and Set_extra closures the replay requires all
89 Set claims on each selection. It requires all selected Set_extra claims,
18 on HOL4 and 15 on Isabelle. Other roots importing Set still
check the 22 Set claims in the first table.
The separate reduced proofs and native iteration refutations above
have different hypotheses.
The full-file checks run in the Lean interpreter. Success on the entire
pinned closure has not been reduced in the kernel. An absent
certificate leaves the truth of the obligation open.

The optional [kernel replay][schema-kernel] reads original declarations
from five files, reducing the import lists and omitting the intervening
declarations. It selects the first Set row, `choose_3` and the
HOL4 universal-set sites. It proves every obligation of that batch,
15 on HOL4 and 12 on Isabelle. It checks the exact sequence of keys and proves named
entailment for each in the corresponding internal target. The
polymorphic sites, empty inclusion and Boolean universal membership
use the same checkers as the intact replay. For the other numeral
sites, the kernel compares the typed sentence directly with a proved
template. For example, `isSubsetOf_3` takes the last two terms on the
right in reverse order. No equality test on numeral payloads or
inference from the spelling of a claim is needed. The replay audits
the transitive axioms of the linking, coverage and transfer proofs.

The separate `patterns` slice proves all eleven original assertions,
refutes changes to a repeated member, a Boolean in a tuple and a
numeric offset, and tests malformed registrations, missing coverage, escaped binders,
incompatible right-hand sides and tuple arguments. The
[corpus check](../../../tests/lem/checkpoint.py) also checks the
reference parser and selected declaration indices.

```sh
python3 -B tests/lem/collection_sites.py
python3 -B tests/lem/collection_roots.py --jobs 2
python3 -B tests/lem/collection_roots.py --check Set Set_extra_arb Set_extra_isa split comprehension iteration
LEAN_NUM_THREADS=4 python3 -B tests/lem/collection_roots.py --check kernel
s=Silmaril.Logic.Lem.Library.Collections.Client.Schemas
make check CHECK_TARGETS="+$s.Tests +$s.Equations.Tests +$s.Finite.Tests +$s.Finite.Cases.Tests +$s.Finite.Comprehension.Tests +$s.Finite.Iteration.Tests +$s.Finite.Split.Tests +$s.SetModule.Tests"
```

Use `--check Set_extra` to run both selections without the arbitrary
parameter. That command exits unsuccessfully with the HOL4 diagnostic.

[schemas]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Thms.lean
[schema-literals]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Literals.lean
[schema-equations]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Equations/Thms.lean
[ranked-equality]: ../../../Silmaril/Logic/Lem/Recursion/Ranked/Equality.lean
[equation-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Equations/Tests.lean
[schema-kernel]: ../../../tests/lem/library/collections/Certificates.lean
[schema-tests]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Tests.lean
[set-patterns]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L204-L308
[standard-collections]: ../../../Silmaril/Logic/Lem/Standard/Carriers.lean
[set-compare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L106-L135
[logical-replay]: ../../../tests/lem/standard/Logical.lean
