# Lem type groups

Import [`Silmaril.Logic.Lem.Datatype`](../../../Silmaril/Logic/Lem/Datatype.lean)
to check an ordered sequence of parsed declarations and build a model of the
generated Core operations. The [worked example](../../../Silmaril/Logic/Lem/Datatype/Examples.lean)
uses the following mutual group, a sized alias and a later wrapper.

```text
type packet ''n 'a = vector 'a (''n + 1)
type cell ''w 'a = <| payload : 'a; next : term 'a ''w |>
and term 'b ''k =
  | End
  | More of cell ''k 'b * nat * term 'b ''k * list (nat * term 'b ''k)
  | Chunk of packet ''k 'b
type box 'b = Box of term 'b 4
```

The example registers a vector interpretation, infers the type arguments
of the exported symbols, updates a cell and puts the result inside a box.
The [pattern compiler](lem-patterns.md) then extracts a number from a nested pair.

```lean
module
import Silmaril.Logic.Lem.Datatype.Examples
meta import Silmaril.Logic.Lem.Datatype.Examples

open Silmaril.Logic.Lem.Datatype

#guard (Examples.run
  "Box (More <| payload = true; next = End |> k End [(n,End)]) -> n | _ -> 0").toOption
  == some (some 42)
```

## Regular groups

The [Lem manual](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html#type-definitions-1)
describes types and definitions in §§7.3 and 7.7. The implementation follows
the pinned [two passes](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2019-L2237)
and [mixed argument grammar](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L235-L311).

1. Supply a module path and [`Source.Env`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean).
   `initial` includes `bool`, `nat` and `list`. Use `external` for imported
   nominal families. Keep the canonical heads in `heads` even when their
   unqualified spellings are hidden. Reserve existing value and field names
   in `ctors` and `fields`. Names are lists of components.
2. Pass the payload of `Surface.DeclNode.types` to
   [`Source.elaborate path env ds`](../../../Silmaril/Logic/Lem/Datatype/Source/Check.lean).
   A successful [`Batch`](../../../Silmaril/Logic/Lem/Datatype/Source/Defs.lean)
   carries a derivation of `DeclaresAll`, a `BodyOf` proof for each inductive
   member and a finite constructor witness for each sort. Use `batch.env` for
   subsequent declarations.
3. For a sequence in one scope use [`Source.elaborateGroups`](../../../Silmaril/Logic/Lem/Datatype/Source/Groups/Defs.lean).
   `Source.typeGroups file` selects only top-level type declarations. Use that
   shortcut only if intervening declarations do not affect resolution.
   `gs.install I` constructs the final type table. `gs.realizes I` proves it
   realizes every group. Opaque declarations register names and use the
   client's interpretation in `I`.
4. `gs.entry? op sizes key` returns an ordinary `Elaboration.Entry` for
   [Core inference](lem-inference.md). Use `.ctor` with the constructor name,
   `.record` with the type name, and `.get` or `.set` with the field name.
   Supply numeric arguments in numeric-slot order. A constructor takes one
   curried argument per source slot. A setter takes the record then the
   replacement. A field index from `Group.field?` identifies the single record
   tag and slot. Record literal elaboration must reorder named assignments into
   declaration order.
5. [`gs.resolver`](../../../Silmaril/Logic/Lem/Datatype/Patterns/Groups.lean)
   extends a `Pattern.Resolver` given an inclusion of the generated model and
   functions resolving constructor and field keys. The scrutinee determines
   all type and numeric arguments, including phantom parameters.

## Changing parameters in a recursive group

The pinned [Coq fixture](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem#L54-L64)
contains two mutual groups. In the first, `L` takes a one-parameter
`w` and `M` returns to `v` with three fixed arguments.

```text
type v 'a 'b 'c
  = J of 'a
  | K of 'b
  | L of (w 'c)
and w 'a =
  | M of ('a -> 'a) * v nat nat nat
```

`J` gives a finite value of `v` and hence a payload for `M`. The
following `x/y` group in the fixture has no finite value. The Standard
linker admits the first group and rejects the second.

Preparation tries `Source.elaborate` first. Its regular groups retain
their tree representation, Core symbols and `Prepared.families` entries.
Otherwise [`Indexed.elaborateUsing`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Source.lean)
uses the same scope, alias expansion and type formation rules.
`Indexed.Batch.bodies` relates every label to the original field at
its original position. A recursive label gives the destination head and
its type and numeric arguments in the parent's parameters.

The [indexed carrier](../../../Silmaril/Logic/Lem/Datatype/Indexed/Defs.lean)
pairs a finite shape from the labeled group's witness search with the
values at its leaves. Traversing an edge computes the next assignment.
The type environments themselves can live in a larger universe than
the stored values. The following laws are in `Indexed.Labels`.

- [`check_iff`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Thms.lean)
  characterizes success by distinct, fresh heads and internal nonemptiness
  of each member at any chosen pointed assignment. `seed_iff` shows why
  the same finite shape works for every assignment.
- `realizes` proves the constructed table implements these carriers
  when the input model realizes the earlier wrappers in the labels.
  `agrees` preserves the old heads. `Realizes.congr` transports the
  realization when both old and allocated heads keep their meanings.
- `Realizes.out` decomposes an instance into its tag and typed slots.
  [`match_iff`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Operators.lean)
  characterizes introduction by a successful tag test and the selected
  payload. `get_update_other` preserves every other field.
- [`Algebra.fold`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Induction.lean)
  visits every recursive position at its own assignment. A
  proposition-valued motive gives simultaneous induction.
  `Realizes.fold_make` is its equation on the actual typed constructor.

On nominal Core values, use
[`Realizes.inductionOn`, `fold_eq` and `fold_unique`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Fold/Thms.lean).
Induction takes one predicate on the member, its assignment and its value,
and a constructor step. `Indexed.Label.All` gives one hypothesis at each
recursive position. For a fold, supply a family of result types indexed
by member and assignment, and a branch per constructor.
`Indexed.Label.mapChildren` keeps the external fields and replaces the
recursive positions with results at their respective assignments.
`Realizes.fold` uses the same traversal as `Algebra.fold`. Any function
satisfying the constructor equations at all assignments equals this fold.

For example, `h.nodeCount i q x` counts constructor occurrences in the
mutual group realized by `h`. The value `L (M f (J n))` has count three
regardless of the function and number. A list containing the same child
twice counts both occurrences. `h.child_lt` proves strict decrease at
every recursive position. `h.select_lt` gives this bound on the payload
of a pattern after a successful tag test. These laws supply a termination
measure for clients. They do not add a recursion rule to the source linker.

Use `Prepared.indexed` for these allocations. `Prepared.lookupCtor`
and `Prepared.lookupField` search both tables. The shared
[`Focus`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Instance/Thms.lean)
provides introduction, projection, field extensionality and pattern
views for both. The [Standard tests](../../../Silmaril/Logic/Lem/Datatype/Indexed/Tests.lean)
cover imports and continuations on both targets, widths that change
on recursive calls, list and pair nesting, record updates and aliases.
They also evaluate the constructor count on exports from the second file.

[`Indexed.Example.linked`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Example.lean)
proves that the parsed source links and its named assertion follows
in the institution of the designated runtime. The outer instance is
`steps (list bool)`. The inner instance is `steps bool`. In this example
`lem_rfl` exposes the generated tests and selectors. The constructor laws
reduce them even when a cast between carrier tables blocks conversion.
The result holds on both prover profiles.

Clients expecting a specific regular schema can check
[`Adapter.UniqueAt P S`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Declaration/Regular.lean).
At the same module path and ordered member names, every regular allocation
must equal `S` and no indexed allocation may compete. Given an actual
`Declared` occurrence and the matching member names, `Declared.regular`
recovers realization of `S` and every constructor export. Word and the
Isabelle variant adapter share this inversion.

### Recursive positions inside earlier nominal types

Standard also accepts the following group without a separate base
constructor for `tree`.

```text
type opt 'a = Absent | Present of 'a
type bin 'a = Tip of 'a | Fork of bin 'a * bin 'a
type kids 'a = opt (bin 'a)
type tree = Roll of kids tree
let leaf = Roll Absent
let branch = Roll (Present (Fork (Tip leaf) (Tip leaf)))
```

`Prepared.wrapper?` recognizes an earlier realized regular member with
one type parameter, any number of length parameters, a finite shape,
and [polynomial fields](../../../Silmaril/Logic/Lem/Datatype/Positive/Polynomial/Defs.lean)
throughout its group. Besides member references, pairs and lists, an
external slot can contain the parameter, Boolean or natural number
labels, and arbitrarily nested products and lists of these. This
matters even for a nonrecursive earlier group, where an entire list
can occupy one external slot. `Uniform.polynomial` includes the older
parameter-only test. Arrows and other named heads inside these slots
are outside the test. They remain available in independent fields
when no recursive occurrence needs to pass through that group.

[`Polynomial.layerEquiv`](../../../Silmaril/Logic/Lem/Datatype/Positive/Polynomial/Thms.lean)
lifts **any** family of slot equivalences to an equivalence on the
simultaneous constructor trees. A slot must decompose into a shape and
an argument at each of its finitely many positions. Both inverse laws
hold even for an empty argument.
[`Positive.Wrapper.equiv`](../../../Silmaril/Logic/Lem/Datatype/Positive/Thms.lean)
applies this construction to the actual earlier carrier, at every
size and pointed argument, given its realization. Shapes retain
constructor choices, list lengths and labels. `Paths.mem_enum` and
`Paths.nodup` justify visiting each child once, even when two children
have equal values. A second run of the finite witness search suppresses parameter
leaves. `empty_iff` and `nonempty_iff` show that a wrapper is inhabited
over a possibly empty argument exactly when it has a parameter-free
shape or the argument is inhabited. `Absent` supplies such a shape.
Replacing `kids tree` by `bin tree` alone would require a child and
leave `tree` without a finite witness.

`Prepared.elaborateIndexed` uses `Indexed.elaborateUsing` with a
lookup keyed by the full nominal head. The check requires that the
head and its earlier dependencies are protected. Declaration rechecking
uses the saved lookup and resolves the original source types again.
`Prepared.ready?` checks the wrapper realizations again if abstract
type substitution rebuilds the carrier table.

`L.form i c j` describes the actual shape of a labeled slot.
`L.check?` searches these shapes, including mandatory children. The
unlabeled layout alone would treat all variable-length slots as lists.
`Indexed.Labels.erase_wrap` preserves the nominal application at every
width. `Realizes.unpack_field` connects decomposition of that Core
value to the recursive interpretation at each position.
`h.ready i c j` supplies the earlier realizations for `fieldEquiv`,
`Label.All` and `Label.mapChildren`. A fold returns the same wrapper
shape with results in its positions. The constructor count in the
example is three for `branch`, counting each occurrence of `leaf`.

For a target representation, construct
[`Indexed.Coordinates.Maps L D R`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Defs.lean)
as `⟨h.ready, e⟩` where `h : L.Realizes D` and `e` gives a carrier
equivalence at each member and assignment. `Coordinates.carrier h`
supplies the canonical maps. `Coordinates.field` uses the earlier
realizations to expose the wrapper shape and maps its positions
individually. For an exhaustive constructor view `v`,
[`view_iff`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Thms.lean)
characterizes the existence of constructor-preserving maps by
surjectivity of the fold from finite trees. Injectivity follows
by induction, including at every position in a wrapper.

[`Indexed.Example.Nested`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Example.lean)
proves an assertion about a parsed `Branch (Present leaf)` by inverting
both constructors. `inHOL4` takes a HOL4 symbol supply and `inIsabelle`
uses the Isabelle translation. They prove entailment in the target
institutions restricted to the linked development's model contract.

Native datatype packages have separate admission rules. For example,
the [record test](../../../Silmaril/Logic/Lem/Datatype/Indexed/Tests.lean)
uses `type branches 'a = <| west : 'a; east : 'a |>` and
`type tree = Leaf of bool | Node of branches tree`. Both Standard
profiles evaluate the nested record update. With
[Lem at the test revision](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd),
[HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f)
also accepts the emitted types. Isabelle2026 rejects the emitted
`datatype` because the record extension `branches_ext` is unregistered
as a bounded natural functor. The checked model and the judgment
translation do not supply that registration.

### Labeled recursive positions and native admission

The manual permits [type applications and arrows](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#types)
in [constructor arguments](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#type-definitions).
These grammar rules give no general positivity guarantee. Two examples
accepted by both native packages are

```text
type marked 'a = Ended of bool | More of bool * 'a
type path = Step of marked path

type batch 'a = Kids of list (bool * 'a)
type tree = Roll of batch tree
```

`Ended false` and `Kids []` permit finite values with no recursive
children. Removing `list` in the second declaration makes the child
mandatory. Both native packages then reject the empty `tree`.

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tests \
  +Silmaril.Logic.Lem.Datatype.Indexed.Tests
```

The [kernel checks](../../../Silmaril/Logic/Lem/Datatype/Positive/Polynomial/Tests.lean)
establish matching and exact whole-file erasure of all four type
installations under each target selection. They also reject the
mandatory-child change and a function domain containing the argument.
The [executable tests](../../../Silmaril/Logic/Lem/Datatype/Indexed/Tests.lean)
read both examples across import boundaries. Each yields `[true, false]`.
The outer constructor counts are two and three respectively. The
second example uses the same child twice.

For a native check, concatenate `marked`, `path`, `trace` into
`label.lem` and `batch`, `tree`, `visits` into `kids.lem` from the
executable tests, separating the strings with newlines. Run
`lem -hol -isa label.lem kids.lem` at the revisions above. In a fresh
theory importing each generated primary theory, use the propositions
from its auxiliary file. Negate `inner` and `second`. HOL4 proves
these signed goals by `simp [tip_def,top_def]` and Isabelle by
`simp add: tip_def top0_def`. The unmodified auxiliary files contain
false assertions. These proofs concern the printed examples only.

The [stock record](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/types.lem#L12)
`t5` has one child field and one Boolean field. Adding
`type tree = Leaf | Wrap of t5 tree` reproduces the Isabelle registration
limit above. The [manual's set example](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/typeclasses.md#L46-L49)
recurses through `set ('a * tree 'a)`. Both stock packages reject the
printed type. A representation by finite sets would require separate
justification.

### Positive function results

```text
type tree = Leaf | Fork of (bool -> tree)
type board 'a = Tile of 'a | Four of ((bool * bool) -> board 'a)
type layers = Node of (bool -> bool -> list layers)
```

For a recursive field, [`Input.read?`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Input.lean)
checks that the expanded domain consists of Booleans and binary
products of supported domains. Its result includes equality to the
original template. `Input.equiv` identifies indices with **all** typed
inputs at every assignment. `mem_enum` and `nodup` cover each once.
The codomain is classified recursively. Domain occurrences, including
ones hidden under a second arrow, fail the check.

[`Seed.power`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Defs.lean)
is a well-founded tree with a subtree at each input. Since the domain
is inhabited, a power has a witness exactly when its codomain does.
An empty list suffices for `layers`. Deleting `Leaf` from `tree` leaves
no witness. The indexed shape has a distinct power tag even though
the unlabeled slot layout uses a list. The regular ground checker
declines this slot.

[`erase_power` and `Realizes.apply_field`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Thms.lean)
preserve the typed arrow and identify application at an input with
interpretation of its subtree. The same constructor inversion,
exhaustiveness and selection laws apply. [`inductionOn`, `fold_eq`,
`fold_unique` and `child_lt`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Fold/Thms.lean)
now give induction hypotheses at every input, a pointwise fold and a
strict count bound at every recursive position. Equal values returned
at different inputs are counted separately.

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Indexed.Power.Example +Silmaril.Logic.Lem.Datatype.Indexed.Tests
```

The [Boolean example](../../../Silmaril/Logic/Lem/Datatype/Indexed/Power/Example.lean)
reads the complete linked source and proves the two Boolean results
by constructor inversion. Each translated assertion is entailed in
the linked target institution exactly when its tested input is true.
The executable import tests check the two board observations and
count five nodes in both the board and the curried list example.

For a separate native test, save `src` as `branch.lem` and concatenate
`board` and `squares` from the executable tests as `square.lem`.
Print with `lem -hol -isa`. In each prover, import the generated
primary theories and negate the second auxiliary proposition
(`no` or `right`). The same simplifications as above prove these
signed observations, omitting `tip_def` for the board. Function
extensionality and datatype injectivity give equality of the two
branches exactly when they agree at every input.

Both provers also accept `type fan 'a = Stop | Children of ('a -> fan 'a)`.
Standard declines it. An arbitrary domain need not admit a finite
enumeration. Earlier nominal domains and arrows inside a wrapper's
external slot are also outside this check. No rule for recursive
function bodies follows from datatype formation.

## Standard file linker

Import [`Datatype.Adapter.Thms`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Thms.lean)
for the hooks and their preservation laws. The executable entry point is
[`Datatype.Adapter.Defs`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Defs.lean).

```lean
module
import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs

open Silmaril.Logic.Lem

private def sources : Elaboration.Sources := [("cell.lem", "
  type cell 'a = <| item : 'a; flag : bool |>
  let old = <| flag = false; item = true |>
  let new = <| old with flag = true |>
  assert saved : new.item
  assert set : new.flag
  assert original : old.flag")]

#guard ((Datatype.Adapter.linkSources .hol .unit sources).map
  fun d => d.2.development.claims.map (·.run)).toOption == some [true, true, false]
```

### Composing adapters

1. Call `Elaboration.parseSources`, then `Datatype.Adapter.prepare target I files`.
   Supply the combined built-ins and external type profiles when using an
   extended library. For each built-in with numeric parameters,
   `initialEnv` checks the supplied profile and nominal identity.
   `Prepared.mixedBuiltins` supplies the same bindings for field
   formation and ordinary signatures. Components sharing a built-in
   must agree on the full profile, including parameter names.
   Preparation uses the common dependency order, imports,
   module aliases and lexical scopes. It allocates carriers for the full set
   of files, including those to be linked later. It grants no value visibility.
   Given `hp : prepare t I files builtins E = .ok P`, `prepare_agrees hp`
   proves agreement with `I` on `builtins ++ E.heads`. Use
   `prepare_builtins hp` and `prepare_external hp` for the two restrictions.
   Alternatively `prepareOver t I files heads builtins E` returns `.plan`
   and `.agrees` on any explicit list of protected heads. Protection
   introduces no lexical names. The [scalar client](../../../Silmaril/Logic/Lem/Datatype/Adapter/LibraryTests.lean)
   uses this witness with `Library.Adapter.adapterAt` on both prover profiles.
2. Compose `P.adapter target` on `P.types` with `Elaboration.Adapter.combine`.
   Call `linkFilesWith` on the original files, or `linkAfter` with previously
   linked imports under the same policy and carriers. Real linking still
   checks every active declaration. New inductive heads need preparation
   before startup. `Prepared.rebase` accepts a table agreeing on all
   protected interpretations.
3. Import [`Datatype.Adapter.Patterns`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Patterns.lean)
   and use `P.withPatterns target` for the combined datatype and pattern
   linker. It installs `P.patternProfile` at each scope. To supply more
   views, use `P.views i w hr hd` with the datatype component
   `i` and the two equalities supplied to either hook. A profile can use
   `Views P` as its evidence, `v.observations` for its shared observations
   and `v.covered ns` to extend its resolver. With independently chosen
   observations use `v.extend ns` or `P.resolver` for checked destructors.
4. For sized constructors, use `ns.constructorAt` to resolve the key
   and `World.familyAt` to read the entire family. Only constructors
   without length parameters have ordinary `World.lookup` entries.
   `P.family? ns (i.includes hr hd) path` also returns a visible constructor as
   a [`Numeric.Family`](../../../Silmaril/Logic/Lem/Numeric/Link/Family.lean).
   `Group.erase_ctorScheme` identifies its specialized type. `family_after`
   proves that its symbol computes the curried tree injection after any
   further linked files. The datatype expression hook obtains sizes
   from the expected type.

Stored-body verifiers can use `World.symbolEq` to compare generated
operators at a common scheme.
[`basis_symbolEq_iff`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Setup/Compare.lean)
proves that comparison succeeds exactly for equal datatype symbols.
It checks the schema, numeric arguments, member, constructor and
operation, including the slot of a getter or setter.
[`namedSymbolEq_iff`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Declaration/Operators.lean)
also checks the published key. The [world extension laws](../../../Silmaril/Logic/Lem/Elaboration/World/Thms.lean)
preserve these comparisons across imports. A packed selector and a
single-field getter remain distinct even if their types coincide.

### Source guarantees

- [`declared` and `declaredWithPatterns`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Thms.lean)
  take a checked development and an occurrence of a type group in its
  inputs. They recover a valid allocation at the original path and
  the meanings of all constructors in the final designated runtime.
  For other policies `declaredIn` needs `Governed P r ds` for the
  particular group. Both direct and premise-based rules on this group
  must entail `Declaration P`. `Governed.union` composes such proofs.
  A library that independently handles an opaque declaration may require
  its own theorem for that declaration. If a client has already
  recovered a declaration rule, `Declaration.after` transports its
  entire postcondition through any certified extension.
- `Assigned.regular` and `Assigned.indexed` include a fresh derivation
  of the whole group in the current
  namespace. The recursive schema must match the allocation, and every type
  binding must match the final ledger. `Assigned.binding` proves that
  each declaration publishes its checked expansion in both the visible
  and exported namespace. Given checked arguments of the declared
  kinds, `Assigned.instantiates` proves the ordinary linker's typing
  judgment by substitution into this body. `Prepared.advance_agrees`
  and `retained` preserve the interpretations of earlier groups.
- [`Declaration`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Declaration/Defs.lean)
  requires the designated runtime to implement every visible constructor
  on all assignments and fields. `Exposes.after` preserves lookup and
  evaluation of ordinary constructors. `ExposesFamily.after` does the
  same for numeric families, at every width and type assignment.
  For an indexed group, the member's own length arity determines the
  channel. `Mixed.Exports.ordinary` and `Mixed.Exports.family` give the
  lookup and runtime equation in the final world.
  Evaluate claims with `Claim.run`. The linker's arbitrary-table
  model has no such datatype guarantee.
- [`Step`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Defs.lean)
  requires child derivations through the common linker. Labels occupy a
  separate namespace. Dotted selection commits to the shortest value prefix,
  then resolves field prefixes in the original scope.
  [`Projects`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Paths.lean)
  requires each shorter prefix to be absent. `FirstPrefix.tokens` and
  `FirstPrefix.unique` prove the split preserves the entire path and
  has only one possible result. The checker verifies
  a permutation of all supplied assignments. `Inputs.observe` and
  `observe_after` specify the new value of each field and preservation of
  every omitted field. `Inputs.unique` proves these equations determine
  the entire record. Introduction requires every field.
- [Linked record laws](../../../Silmaril/Logic/Lem/Datatype/Adapter/Observation/Thms.lean)
  recover those equations for the actual lowered term in the final
  designated runtime. `GovernsRecords.record` characterizes its value
  by all its projections. `Inputs.written` gives a typed right-hand
  side for each source assignment. `Inputs.unwritten` gives the
  original record and its projection for each absent label.
  `GovernsRecords.select` follows lexical splits to a single field
  and its lowered operand. `Selection.excludesGlobal` rules out a
  competing qualified value or constructor. `Projects.unique_terminal`
  proves that all complete decompositions end at the same operand and
  field. A direct `Step.get` requires both the field binding and
  `Projects.Terminal`, which excludes skipping a shorter field prefix.
- [`Coverage.unfolding`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Coverage/Thms.lean)
  proves the observation equation on recursive carriers using finite path
  length. The routes expose the tag, payload and record fields to the
  existing sufficient coverage test. The last tag needs only a lower bound
  because the number of alternatives is known.

The [source tests](../../../Silmaril/Logic/Lem/Datatype/Adapter/Tests.lean)
include changed declarations, reversed file order, a typed continuation,
nested module aliases, reordered polymorphic fields, sized constructors,
and exhaustive and incomplete matches through the pattern linker.
Imported abbreviations retain their declaration-site meaning across
shadowing. Ordinary signatures and annotations support mixed profiles
at closed numeric arguments. For example, after `type word 'b ''n = code
(''n + 1) 'b`, `word bool 3` checks against `code 4 bool` under the
original binding of `code`. Definitions quantified over numeric
parameters require a separate numeric policy. A sized record
needs an expected type or an existing record to update. A phantom parameter
can also require an annotation. Partial or inconsistent field assignments
are rejected at construction.

### Record types in unsigned functions

Standard supplies the [field scheme](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Signature.lean)
and the ordinary lexical projection rules to the
[shared constraint pass](../../../Silmaril/Logic/Lem/Sugar/Adapter/Hints.lean).
For instance, the following Lem declarations need no function signatures.

```text
type box 'a = <| item : 'a; saved : bool |>
type event = <| payload : box bool; flag : bool |>
let make x b = let v = <| item = x; saved = b |> in <| payload = v; flag = b |>
let read r = r.payload.item
let save r = <| r with saved = true |>
let both r s = (r.item, s.item)
```

Each label contributes a fresh instance of its declared selector arrow.
All assignments in one record share a receiver type. An update also
equates it with the type of the old value. In `make`, the second
literal fixes the type of `v` and thus of `x`. In `both`, the two
boxes can have different element types. The [tests](../../../Silmaril/Logic/Lem/Standard/Tests.lean)
cover qualified paths, shadowing, conflicting owners and invalid
assignments. The [PPC replay](lem-words.md#ppc-bitwise-compatibility)
includes the original unannotated generators of machine identifiers.

`FieldSignature.specializes` identifies the instantiated receiver and
slot for each visible unsized label. The proposal pass is bounded and
can omit constraints from unsupported subexpressions. It neither
guesses numeric widths nor establishes principality for source terms.
For an annotation-free function with a recognized label, the ordinary
checker must still lower the entire body at the exported scheme.
Existing signatures and annotation checks retain precedence.

### Tuple grouping in constructors, projections and updates

A flat triple and a pair ending in a pair have the same Core carrier.
Lem distinguishes their types, including when no one uses the value.
For example, both Standard targets accept the following program.

```lem
type cell 'a = <| pos : 'a; saved : bool |>
type box = Box of (bool * bool * bool)
let p = <| pos = (false,true,false); saved = false |>
let q = <| p with saved = true |>
let x = Box q.pos
let y = match q.pos with (_,b,_) -> b end
```

Both reject `let bad = Box (false,(true,false))` and
`let bad = <| p with pos = (false,(true,false)) |>` on their own.
See the original [update and projection rules](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1304-L1316)
and [common receiver check](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1618-L1632).

- Constructor applications with an ambiguous operand use the common
  application checker and the original scheme. A clear nominal result
  alone cannot validate a constructor argument or a record assignment.
- [`Runtime.checkInputs`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Record.lean)
  returns a complete assignment of slots, child lowerings and
  `Runtime.GroupedFields`. Either every supplied slot has unique
  grouping, or every written field specializes its selector at one
  receiver key and has that grouping at its actual carrier. An update
  checks the preceding record at the same key. When an assignment
  needs a key, recursive checking passes it into the operand, including
  function parameters. The legacy ungrouped callback rejects such slots.
- [`Keys.record_iff`](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Thms.lean)
  characterizes an ambiguous record expression by `Shape.Supplied`.
  A candidate can come from an annotation, the update base, or
  independently readable occurrences of parameters in different fields.
- [`Projects.grouping_iff`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Observation/Thms.lean)
  applies to any chain of lexical splits ending at a terminal field
  and any ambiguous result key. The original expression has that key
  exactly when its terminal operand has a key at which the declared
  selector yields the result. `Projects.unique_terminal` identifies
  the same operand and label for evaluation. `Projects.bare` and
  `Projects.resolved` discharge the terminal-path premise of the
  local and global name laws.

See the [field schemes and pattern rules](lem-patterns.md#datatype-fields).
For a parent with length parameters, `Namespace.fieldBindingAt`
specializes the selector at the receiver's sizes. Record literals,
partial updates and chained projections use the same selector as
record patterns. The original symbolic key must be available when a
template has ambiguous grouping. Supplying only its erased type in
an external environment is insufficient.

For a sized constructor, value and constructor resolution must
identify the same canonical key. The lookup checks the installed family
profile. When the nominal result and its grouped parameters are known,
the checker passes the original domains down the application spine.
It also checks bare constructors and partial applications at their
remaining arrow types.

- [`IndexedName.grouping_iff`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Observation/Thms.lean)
  equates expression grouping with the constructor domains in the
  pattern rules. It assumes an ambiguous arrow or result and a free
  indexed name. For an ordinary lookup, `IndexedName.excluded` supplies
  the extra premise of `Shape.Grouping.global_iff` and
  `Shape.Of.global_instance`.
- [`IndexedName.arrow_iff`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Indexed/Thms.lean)
  gives those domains explicitly. Given the declared symbolic arrow
  and the installed binding at the selected sizes, the argument
  list must specialize every payload in order with one valid type
  substitution. This check needs a known result, for example from a
  signature. It cannot infer unconstrained lengths.

The [indexed client](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Indexed/Tests.lean)
uses a reexported mixed profile, a computed length and two tuple
groupings with the same Core type. Kernel tests reject unused
constructions and an update. Run
`lake build --wfail +Silmaril.Logic.Lem.Datatype.Adapter.Expression.Indexed.Tests`.

The [import regressions](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Tests.lean)
include kernel proofs of rejection at a constructor, a record literal
and an update. Run `bash tests/lem/patterns.sh` to compare the
original import clients with the pinned compiler and generated OCaml.

### Tuple grouping through type abbreviations

Cmm declares [`complete_execution` and `Leaf`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L266-L284).
A leaf takes a predicate of a triple. A predicate of a pair whose second
component is a pair has the same Core type. It is an invalid argument.

- [`Source.Entry`](../../../Silmaril/Logic/Lem/Elaboration/Scope/Profiles.lean)
  has the ordinary body and an optional `TupleShape.Symbolic.Key` of
  that body. The key is valid and lowers to the symbolic body before
  any lengths are chosen. `Entry.HasKey.unique` identifies the key used
  at any reference. Without a stored key, the template must have
  unique grouping. `TupleShape.Symbolic.clear_erase` proves that this
  test is independent of the length assignment.
- [`Source.Declares.abbreviation`](../../../Silmaril/Logic/Lem/Datatype/Source/Groups/Thms.lean)
  identifies the entry installed by a checked declaration.
  `Frozen.original` recovers `KeyOf` for that expression in the
  preceding scope. `KeyOf.lower` recovers ordinary `Forms`. Ordered
  tuple slots, arrow domains and codomains, and previously declared
  applications compose. An application uses the key of the resolved
  entry and the source key of each type argument.
- [`Assigned.abbreviation`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Thms.lean)
  needs a checked group, the position of the declaration within that group
  and its abbreviation syntax. It derives the preceding scope, the
  original grouping and equal entries in the carrier ledger, local
  scope and exports. It covers both regular and indexed groups.
- For arguments fitting the profile, `Arg.expandKey_erase` gives the
  grouped specialization at **every** assignment of lengths.
  `Arg.expandKey_lower` identifies its ordinary type.
  [`Namespace.typeBindingAt_overlay` and `typeBindingAt_qualified`](../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean)
  transport the whole entry. Only the new arguments use the caller's
  namespace. An external provider can write `{params := p, body := t}`
  for a uniquely grouped template or provide a checked `key?`.

The [import tests](../../../Silmaril/Logic/Lem/Datatype/Adapter/Standard/Tests.lean)
check shadowing, a module alias and reexport, numeric substitution,
updates, function fields and unused invalid declarations. A kernel
example identifies the exact triple exported by a second file. The
[pin replay](../../../tests/lem/DatatypeRecords.lean) preserves Cmm's
abstract types, directives and all type groups through the tree.
On both targets it constructs and matches a leaf, applies the selected
predicate to executions with empty and singleton relation lists and
checks that only the empty list passes. It also rejects the unused
invalid leaf.
This slice ends before the recursive definition of `apply_tree`.

### Record laws for Standard clients

The [Standard entry point](../../../Silmaril/Logic/Lem/Standard/Defs.lean)
prepares the carriers and combines the hooks. Use
[`GovernsRecords.standard` and `standardSelection`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Standard/Thms.lean)
to retrieve field laws after any imports. For example, the following
works for a record literal or an update in an arbitrary local context.

```lean
module
import Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms

open Silmaril.Logic.Lem Elaboration Datatype.Adapter

example {target ss} (d : Standard.Linked target ss) {ns ps ls Γ old fs a}
    (t : Checked d.development.world ns ps ls Γ (.record old fs) a) :
    RecordValue (ps := ps) (ls := ls) d.prepared.groups d.development.world ns old fs t.term :=
  (GovernsRecords.standard d.prepared).record d.development.files.extension.rules_eq t.lowers
```

For an explicit projection use `Selection.field`. For an identifier use
`Selection.path` with its first visible value prefix. A qualified value
name without such a prefix falls outside this rule. The
[Standard regression](../../../Silmaril/Logic/Lem/Datatype/Adapter/Standard/Tests.lean)
attaches `FieldValue` to all six assertions about an imported record
with a vector field. It runs both profiles in a single batch and by
`Standard.linkAfter`.

For a custom policy, `Rules.Included` lets the datatype hook issue
certificates. To recover equations from arbitrary `Lowers` derivations,
prove `GovernsRecords` on the specified record forms. Its `union` law
combines the restrictions of the components. The proof transports
premises through the certified extension and uses injectivity of Core
erasure to identify the final term.

## Admission and semantic guarantees

- [`Forms`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean)
  checks names relative to the visible table, argument kinds and arities.
  Alias bodies see earlier declarations. Record and variant bodies see the
  complete group. [`Arg.expand_erase`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean)
  relates alias expansion to simultaneous Core substitution at every numeric
  assignment, using [`Numeric.Ty` and the shared length checker](lem-numeric.md).
  `FieldOf` preserves that specialized type at the original slot.
- [`Group.check_iff`](../../../Silmaril/Logic/Lem/Datatype/Model/Thms.lean)
  characterizes acceptance by distinct heads, freshness relative to the
  external heads and nonempty finite tree carriers at any pointed assignment.
  A product needs both witnesses. A list can start empty. Each round keeps
  existing witnesses and tries constructors using the previous round's
  witnesses. If a round adds nothing, structural induction rules out every
  missing sort. The number of members therefore bounds the search.
- [`Groups.eval_extend`](../../../Silmaril/Logic/Lem/Datatype/Source/Groups/Thms.lean)
  preserves old evaluation across the change of type table. `SchemesOver`
  restricts old symbol types to the original heads. `TermOver` checks type
  arguments, binder domains and application result types. Local values must
  agree up to type transport. For one batch, [`eval_liftEnv`](../../../Silmaril/Logic/Lem/Datatype/Extension/Thms.lean)
  constructs that transport from an old context. With the final table fixed,
  `gs.model` takes a base term model and `gs.reduct` recovers it exactly.
- [`Realizes.out`](../../../Silmaril/Logic/Lem/Datatype/Model/Defs.lean)
  is a bijection from each nominal carrier to its tagged, typed fields.
  The generated model satisfies injectivity, disjointness, exhaustiveness,
  record reconstruction and update laws. [Mutual induction and fold uniqueness](../../../Silmaril/Logic/Lem/Datatype/Induction/Thms.lean)
  traverse every recursive position in products and lists. The simultaneous
  fold is a shallow Lean operation.
- [Curried and tuple introduction](../../../Silmaril/Logic/Lem/Datatype/Operators/Thms.lean)
  agree. [`payload_at`](../../../Silmaril/Logic/Lem/Datatype/Patterns/Thms.lean)
  proves the test and selector jointly invert introduction at every instance.
  A selector is total and its value on a miss is unused. The standard adapter adds
  certified coverage routes to these primitive views. [`hol_read_write`](../../../Silmaril/Logic/Lem/Datatype/ToHOL/Thms.lean)
  transfers the field equation to the induced internal HOL model.
- [`Simple.ctor_type`, `encode_node` and `encode_bijective`](../../../Silmaril/Logic/Lem/Datatype/Simple/Thms.lean)
  relate the [original simple API](lem-core.md#simple-inductive-datatypes)
  to singleton groups. Its existing W-type fold implements the bijection.

## Scope

Independent fields can contain any Core type, including functions and
applications of existing operators. The regular API requires equal
counts of type and length parameters, with recursive references
preserving each slot after alias expansion. The indexed API also
accepts different counts and changing arguments. Both admit recursion
directly and through lists and products. Type arguments on recursive
edges may mention parameters and previously available heads. Recursive
occurrences inside those arguments require a separate rule, such as
the [unary iteration rule](#scoped-standard-allocation). The indexed API
also admits [positive function results](#positive-function-results)
over closed Boolean products.
Only the indexed API traverses earlier nominal wrappers, subject to
the polynomial field check above. Dependent result indices and open length
constraints are outside this fragment. Acceptance of a parameter-changing
group by a native prover's datatype package is a separate obligation.

The caller supplies name visibility, external carriers and any target
representation laws. The [coverage map](lem-coverage.md#variable-names-on-nominal-types-77)
describes the admitted name sections. Formation uses a configurable
nesting limit in `lowerType`.
The carrier and operator laws do not certify the upstream parser, other
declarations in a file or an external HOL backend.

### Trees with a full set of children

In the [pinned manual](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L768-L770),
`Node` has field `set ('a * tree 'a)`. Lem accepts the declaration
and emits it for HOL4 and Isabelle. The [kernel example](../../../Silmaril/Logic/Lem/Datatype/Source/FullSet/Tests.lean)
recovers type formation for the original parsed field. Both Standard
profiles report the interpretation failure at the field.

[FullSet.noNode](../../../Silmaril/Logic/Lem/Datatype/Source/FullSet/Thms.lean)
rules out an injective constructor from the full powerset of `A × T`
to `T` whenever `A` is nonempty. Pull a subset of `T` back along
the second projection. Reading at one fixed label recovers that
subset, so an injective constructor would contradict Cantor's theorem.
`diagnostic_sound` applies this argument to Boolean predicates when
`Sugar.Sets.Realizes` holds. Core supplies a point for the label.
The recognizer requires the expanded nominal set head, a product and
the exact recursive instance at the checked sizes. It makes no claim
about finite sets or other recursive shapes.

### Iterated applications of the same unary type

```text
type nest 'a = Stop | More of 'a * nest (nest 'a)
```

Here the head being defined occurs *inside* a recursive argument.
Neither an earlier wrapper nor an external argument to
`Indexed.Label.child` can represent that occurrence. Standard uses a separate
[formation check](../../../Silmaril/Logic/Lem/Datatype/Nested/Source.lean)
that supplies a typed declaration and an independent model.

`Nested.check path E d` uses the ordinary lexical declarations and
type lookup for one variant with one type parameter and no numeric
parameters. Each field must expand to the parameter under zero or
more applications of the **same** head. One constructor must use
only depth-zero fields. The check retains the names, order and full
source types. `Typed.fields` requires formation and equality with the
reconstructed Core type at every slot. The check compares expanded
types and never relies on injectivity of an abbreviation.

The [trees](../../../Silmaril/Logic/Lem/Datatype/Nested/Defs.lean)
at level zero store an argument. At level `n + 1` the children of a
constructor have levels `d + n` for their respective field depths
`d`. The [shift equivalence](../../../Silmaril/Logic/Lem/Datatype/Nested/Thms.lean)
moves one level into the type argument, preserving the tag and
shifting every child. Its inverse substitutes trees for argument
leaves. The recursion is structural even when a child's level grows.

[`Family.install`](../../../Silmaril/Logic/Lem/Datatype/Nested/Model.lean)
gives a pointed interpretation at every assignment and preserves
earlier heads. For any model realizing it, `levels` identifies the
interpretation of an iterated Core type with the corresponding tree.
The [operators](../../../Silmaril/Logic/Lem/Datatype/Nested/Operators.lean)
use the existing curried constructor and method vocabulary.
Constructor inversion, disjointness, selection,
[simultaneous induction and fold uniqueness](../../../Silmaril/Logic/Lem/Datatype/Nested/Induction.lean)
hold at the stated levels.

The opt-in [linker hooks](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Thms.lean)
take a realizing model and a ledger of earlier heads. At the actual
declaration they recheck the original fields in the visible namespace,
compare the entire layout and check each name resolves to its own tag.
The type publication uses the existing adapter. At any occurrence in a
successfully linked batch, `declaredIn` recovers that publication and
the exact lookup and runtime of every curried constructor at every
assignment. These equations concern the designated runtime. They
persist through later definitions and primitive installations.

This policy handles one preallocated family and ordinary expressions.
The [whole-file reader](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Whole.lean)
uses a zero-operand contract with the same lexical formation in every
continuation. It adds no recursive function or pattern rules.
The earlier-head restriction on indexed arguments is unchanged.

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Nested.Tests \
  +Silmaril.Logic.Lem.Datatype.Nested.Link.Tests \
  +Silmaril.Logic.Lem.Datatype.Nested.Link.Example \
  +Silmaril.Logic.Lem.Datatype.Nested.Link.Standard \
  +Silmaril.Logic.Lem.Datatype.Nested.Link.ScopeTests
```

The [kernel tests](../../../Silmaril/Logic/Lem/Datatype/Nested/Tests.lean)
distinguish the original constructor scheme from the collapsed one,
construct a value corresponding to `More true (More Stop Stop)` in
every realizing model, and invert its outer constructor. They also
check a third nesting level, two abbreviations that discard different
arguments, and unsupported fields and missing witnesses.

The [client tests](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Tests.lean)
check the whole original declaration and `let tip = More true (More Stop Stop)`
in the kernel for both selections. Lookup gives `tip` the type `nest bool`
and retains both applications in the scheme of `More`. With an explicit
result annotation, the kernel checks both linking and whole-file reading.
`Family.apply_eq` identifies the empty nominal size vector with the
constant-zero vector. Using the source vector allows the type
transport at the annotated occurrence to reduce. The tests reject duplicate names, a shallower
declaration against the original layout, and `More true (More true Stop)`.
The shallower declaration is valid on its own. Pinned Lem accepts it
and rejects the other two mutations.

For matches, [`Matching.withPatterns`](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Patterns.lean)
adds the existing pattern compiler and the same nominal `Method`
operations used by regular and indexed groups. A pattern head checks
the full instantiated type. The nullary and packed-payload inverses
hold under arbitrary type substitutions in any runtime including
the method model. The [reader](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Read.lean)
checks constructor order, proves each resolver key is the original
qualified spelling, and reconstructs the scrutinee and all rows.
Licensing and realization use the ordinary first-match laws. The
reader covers singleton type installations and strict pattern
expressions. It declines other installation jobs.

In the [complete example](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Example.lean),
the first assertion matches `tip` against `More b (More _ _)`.
The second matches against `More b Stop`. Both return `b` on a
hit and `false` on a miss. The kernel evaluates the two flags,
rejects swapped constructor spellings and checks the entire file.
`whole` locates both assertions in one matching source tree and
proves the first true and the second false at their original scopes.
`targets` transfers those results through the linked development's
model contract. Each induced target room entails the first translated
assertion and does not entail the second. This agreement concerns
the designated model and its target expansions.

#### Scoped Standard allocation

[Preparation](../../../Silmaril/Logic/Lem/Datatype/Adapter/Setup/Check.lean)
tries the regular and indexed rules first. The fallback requires a
singleton accepted by `Nested.check` and at least one slot of depth
two or greater. It protects the qualified head and saves the preceding
ledger, layout and ordered spellings. Carrier changes must preserve
the head. Rebuilding an abstract carrier replays these groups in
dependency order. With no nested groups the primitive basis is
definitionally the original one.

At the actual installation, [`Prepared.iteration`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Declaration/Nested.lean)
checks the declaration again in the visible namespace. It requires
the same family, constructor names and frozen type bindings. Installation
requires fresh constructor keys. Patterns resolve visible keys and
use the same typed views as the opt-in policy.
[`Declared.iteration`](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Allocated.lean)
recovers the checked allocation and every constructor equation in
the final frame when no regular or indexed allocation competes at
that path and member list. For fixed realizing carriers,
[`nested_unique`](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Assignments.lean)
gives a unique primitive table. The existing zero-operand datatype
contract covers the installation.

The [annotated Standard client](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Standard.lean)
uses the default `readLinked?` on the entire file, including both
matches above. For both selections, `exactLink`, `constructors`,
`source` and `targets` check the source link, constructor laws,
original assertions and both target entailment equivalences in the
Lean kernel. The [executable regressions](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/ScopeTests.lean)
also cover multiple nested heads, indexed and regular neighbours,
a qualified module alias, distinct type projections, Cmm carrier
rebuilding, missing imports and invalid declarations or payloads.

#### Simultaneous nested variants

Use [`Nested.Mutual.elaborate`](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Source.lean)
and `prepare` to interpret a group with two or more members and at
least one group head inside another's type arguments. This is an
opt-in policy. The Standard fallback above and the earlier-head
condition on indexed substitutions are unchanged.

The shared header allows any common positive parameter count. After
lexical lookup and abbreviation expansion, each field must be a
parameter or an application of a group member to an ordered vector
of such expressions. Parameters may be permuted, repeated or unused.
Each member needs a constructor with only parameter fields, possibly
none. These constructors supply inhabitants at every pointed
assignment. The rule excludes differing arities, numeric widths,
external wrappers and arrows. It adds no recursive function rule.

The [model](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Model.lean)
uses well-founded trees indexed by type expressions. At a node, the
children's indices substitute the actual type arguments into the
declared fields. `Tree.substEquiv` joins trees at parameter leaves
and cuts them apart using the original expression. No inverse of a
type abbreviation or of the substitution is needed.
[`rebase_eq`](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Thms.lean)
proves that the change of assignment transports each child by type
equality alone. `make_iff` preserves and reflects the constructor,
tag and fields. `induction_iff` gives simultaneous induction even
when a child's type expression grows.

The supplied branching adapter rechecks the declaration in its actual
scope, comparing the layout and every argument of every slot.
[`installed` and `linked_iff`](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Whole.lean)
use the final world's qualified lookups. Every constructor must
be present. Closure at those runtime operations and the parameter
leaves is equivalent to the predicate holding throughout the family.
`agrees` protects earlier heads, and `realizes_of` permits later
allocations that retain the group's meanings.

The [parsed client](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Example.lean)
uses `Across (L (U true)) : upper bool`, where the payload of
`Across` has type `lower (upper 'a)` and that of `Back` has type
`upper (lower 'a)`. For each selection, `whole` supplies one
matching source history. Matching the innermost `U b` and returning
`b` is true. Matching an inner `Across _` is false. The two
translations are entailed exactly for the true claim in the linked
HOL4 and Isabelle/HOL institutions. The
[regressions](../../../Silmaril/Logic/Lem/Datatype/Nested/Mutual/Tests.lean)
also check binary formation and reject reuse after a swap or collapse
of inner arguments. The whole-file observation proof is unary.

```sh
lake --wfail build +Silmaril.Logic.Lem.Datatype.Nested.Mutual.Tests
```

#### Native output

Printing the singleton nested sources with the pinned Lem compiler succeeds for both targets.
Loading the output is a different check. Isabelle2026 rejects the
recursive type arguments. HOL4 installs
`More : 'a -> 'a nest -> 'a nest`, losing one application. Appending
`let tip : nest bool = More true (More Stop Stop)` causes HOL4 type
analysis to fail. The inferred and annotated clients with the two
assertions also fail to load in both provers. These observations do not certify the external
datatype packages or either printer.

For the simultaneous example, save the source string from
`Mutual.Example.src` as `pair.lem`. [Lem at `3802cb04`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
prints it with `lem -hol -isa pair.lem`. Both selections reject
`U (L true)` and `L true` in place of `L (U true)`.
The HOL4 script prints only `Across of lower` and `Back of upper`.
With [HOL4 at `b92a6db5`](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f),
`Holmake pairTheory.uo` fails in `Thm.setCT`. Isabelle2026 rejects
the recursive type arguments in `Pair.thy`. Neither native kernel
establishes these observations.

## Recursive functions over a linked datatype

The [OCaml Light replay](../../../tests/lem/recursion/Collect.lean)
combines three opt-in components in `Recursion.Nominal`. The hooks
for checking residuals after `Standard.prepare` are shown below. The
replay additionally requires original RHSs as described in the next section.

```lean
let hooks := (Predicate.extend p rfl (Collect.extend p rfl (Mutual.adapter p))).hooks
let dev ← linkFilesWith _ _ hooks fs
```

Import [Mutual.Linked](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Linked.lean)
for simultaneous recursion over a ground regular group. Each sort has
one function. An annotated function matches its last argument and
lists every constructor in declaration order. Unsigned equations may
put that constructor before other binders and may reorder the arms.
They must cover every constructor exactly once and return the
corresponding sort. The unsigned recursive schemes are monomorphic proposals.
Installation checks every body in the preceding world.

Direct calls can change parameters. A callback over a list of children
must forward the parameters unchanged. The adapter checks the
meaning of the imported `List.map`. It supports both plain children
and labeled pairs, including reconstruction with the original label.

A non-recursive wrapper such as
[`shiftTsig`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1334)
can map an earlier traversal over labeled children. `Split.labeled?`
proposes a scheme with a polymorphic label from the actual symbol.
`Split.labeledType_subst` gives its types at every label assignment.
Only a type crosses the proposal boundary. The ordinary checker
elaborates the original map and callback at that scheme, so the
result still depends on the linked implementation of map.

- `Mutual.site? dev key` finds a public name and its original job.
  `Site.linked` recovers all the lowered bodies and equations in the
  client runtime under `Owns`. The adapter and the components above
  have ownership proofs. `Rows.annotated` recovers the matched family
  and `Rows.unsigned` identifies the equation for an unsigned position.
- `Exports.inductionOn` proves an invariant relating each input to
  the public function on that input, for all extra parameters. The
  constructor step may assume the invariant on the recursive children
  of each field. It uses the checked residual in the declaring scope.
- The [small OCaml Light example](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Split/Example.lean)
  recovers the original `definitions_snoc` equations with a reduced
  payload type. Executable guards check the order in an importing module.
- [`Code.local_on` and `Code.unique`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Thms.lean)
  establish dependence only on strict children and uniqueness of the
  simultaneous solution on the realized carriers.
- [`Linked.public_row`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Constructors.lean)
  identifies the constructor in the final runtime given the original
  type group, matching names, policy ownership and a unique schema.

### Equations on the original right-hand sides

Import [Mutual.Written.Linked](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Linked.lean)
and use `Mutual.Written.adapter p` in place of `Mutual.adapter p`
to require a typed source tree for every row of every nominal traversal.
Both use the same installer. `Written.adapterFor p want` checks all
rows of a group if **any** of its public keys satisfies `want`.
Unselected groups keep the ordinary residual checks. A selected group
with even one unreadable RHS fails installation.

Given `site : Mutual.Site dev k`, `Written.linked site (.adapter p)`
proves existence of a `Solution` in the development linked with the
strict adapter. For the selective adapter use
`Written.linkedAt site (.adapterFor p want) selected`, where
`selected : want k`. `Written.Owns.union` combines ownership proofs
including `.predicate` and `.collect`. The site identifies an active
source installation and its canonical public export.
[`Written.Relations`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Relations.lean)
provides `Written.ownsRelations` and `Written.Owns.mapped` when
combining original nominal equations with mapped inductive groups.

- `Written.covers` accounts for every binding occurrence and match row.
  `Solution.origin` locates each RHS in the actual job. In split rows
  `Rows.rhs` abstracts the trailing parameters over the written body.
- `Solution.typed` uses the common source judgment on those expressions.
  `Capture.lowers` gives each erased term in the reader’s world.
  `Capture.frame_eq` identifies its frozen frame with the original installation.
  Their locals are the group functions, parameters, constructor bindings
  and any named scrutinee. `Trees.rhs` interprets each tree on an
  arbitrary table of candidate functions. In particular a callback
  binds the actual label and child, and an application evaluates its
  written arguments. There are no fold slots in this interpretation.
- `Solution.exact` and `Solution.final_iff` identify the unique
  simultaneous solution with the functions in the final runtime.
  `Solution.inductionOn` uses the original RHS in the constructor step.
  [`Solution.public_row`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Constructors.lean)
  additionally identifies the public constructor under the same
  type declaration, names, ownership and uniqueness hypotheses as
  `Linked.public_row`.

[`Written.read?`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Check.lean)
takes a common `Reconstruction.Expression.Read.Step` for any joint
profile. Its guide substitutes the declared functions for the fold
slots and contracts applications introduced by substitution. The
reader must recover the original source at that exact term, with
matching symbols and type arguments. An artificial map for unused
slots must disappear before reading. The
[installed profile](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Scope.lean)
combines labeled callbacks, strict first-match clauses, qualified
class references and [marked inline uses](lem-expression-reader.md). Marked identifiers
are interpreted at their public symbol. The code uses the saved typed
body and its existing agreement proof. All children use the joint
profile, including underneath newly bound variables.

[`Certificate.lowers`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Thms.lean)
requires local licensing. `Certificate.evaluate`, `local_on` and
`equations_iff` work at any interpretation realizing the nominal
carriers, the data and list primitives, the chosen map if present,
and the local form laws. `ScopeData.licensed` and `ScopeData.realizes`
prove the form laws for the installed profile. The readback checks
syntax only. It never tests the result of a recursive computation.

The first replay below checks **220 RHSs for 45 nominal functions in
15 signed groups**, including
[filtered substitution under binders](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1021-L1072).
It also checks the four predicates and two collectors separately.
The second checks **64 RHSs for 11 functions in six split groups**.
Both check import resolution, declaration lines and client results on
HOL4 and Isabelle. The bulk replays are executable tests. Small
[kernel examples](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Example.lean)
cover a changing parameter and imported inline references.
[Callback tests](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Tests.lean)
reject a same-typed label swap. The
[executable client](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Written/Replay.lean)
also checks nested matches, ordered results, a parent call and a
replacement for the linked map.

The checker has bounded search and tries one plain callback spelling
at a time per row. More general combinations of explicit and
partially applied callbacks, complex inline substitutions and
indexed recursive groups can require other derivations. This result
concerns the linked mathematical runtime and its chosen lexical
interpretations. It does not prove termination or correctness of
generated native programs.

```sh
python3 -B tests/lem/recursion/collect.py --mutual --full
python3 -B tests/lem/recursion/collect.py --equations
```

Both commands check clients importing the complete pinned file in Lem.
The first checks the unchanged prefix through line 1251, compares
selected results with generated OCaml, then reports diagnostics for
the full file. The second checks the unchanged prefix through line 1470,
including the intervening list functions. Both use all 17 transitive
library imports. Neither prefix includes the following inductive relations.
The pinned Lem type checker accepts both clients. The OCaml compiler
rejects the longer prefix because the generated code binds `shiftt`
repeatedly. The [relation regression](../../../tests/lem/indreln/chain.py)
checks the same diagnostic for the complete file.

### Complete recursive operands and primitive assignments

[Mutual.Whole.Read](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Read.lean)
connects this same adapter to [whole-file reconstruction](lem-coverage.md).
The `Mutual.Whole` namespace provides the following entry points.

- `install? owner hr i` checks selection at the actual installation.
  Given `Written.Owns` for the active rules, `authorized` derives
  `Ready` from the declaration evidence and `Requested`. `covered_iff`
  identifies this with `Covered (contract P t)`. `Ready.include`
  carries the same trees into a larger contract.
- `reader p want` combines nominal groups with the shared datatype
  contract, using ordinary expression rules for other definitions and
  claims. It declines special type allocations in `Num` and
  `Machine_word`, other installation kinds and unselected groups.
  `Reader.covers` checks every job. `install? owner` is a shared
  `InstallReader`. Use `Reader.union` to add it to a more expressive
  reader. `InstallReader.atTypes` adapts it to `ReaderAt.union` while
  preserving the other reader's expression handlers.
- `linked` and `linkedAt` recover the declaring step and its continuation
  from a public site. `Group.inhabited` proves there is an operand.
  `order` gives a bijection with the positions in the original
  declaration. `Matches.operands` identifies the exact chosen context
  and tree at every position, including repeated source expressions.

A signed function has one operand, the entire match. Its first child
reads the scrutinee through any grouping. The remaining children are
the original arms, with the checked constructor binders in scope.
`Signed.Start.evaluate` uses the inverse constructor decomposition and
preserves the interpretation of arbitrary child forms. A split function
has one operand per equation. `Written.Boundary` tracks only the ordinary
lambdas introduced for parameters after the constructor. `Trailing.focus`
projects the exact written body using the shared `Binding.Focus`.
`Trailing.result` recovers its declared nominal type and `Trailing.evaluate`
rebinds those arguments. A different extension rule at an introduced
lambda is rejected. Neither case uses a size or type parameter in its
outer context. Each operand has one instance.

[Group.exact](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Defs.lean)
characterizes the unique solution of the original equations in the
reduct of the successor runtime. `Group.after` preserves it through a
client. [Group.consistent and Group.installed_eq](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Models.lean)
identify the unique fresh primitive table with both the restriction
to the public symbols and the fold implementation. For another old
interpretation, `extension` proves a unique admitted extension in the
sum of the old and fresh signatures. It requires admission to the old
contract, a realized nominal group, ordinary data and list laws, the
map law if a slot was supplied, and realization of the certified
expression handlers at every assignment. It makes no claim for an
arbitrary unrestricted interpretation of imports.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Example
```

[Kernel examples](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Example.lean)
cover all three files of a mutual traversal and both original
[`definitions_snoc` equations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1336-L1339)
with a smaller payload type. A link with no selected members fails
the coverage check. The two pinned executable replays above also
check 45 complete matches and 64 split bodies across 21 groups.
The 45 matches contain 220 arms, including mapped callbacks.

### Nominal functions under primitive-input policies

Import [Mutual.Whole.Inputs.Read](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Inputs/Read.lean)
to use [Standard's input laws](lem-standard.md#when-every-installation-has-a-source-contract).
`Inputs.meaning` requires a group with exactly the chosen plan and trees.
For every such group, `Solves` specifies the unique solution of the
original equations. Both old globals and fresh public functions are
read from one interpretation along the actual installation maps.

* `pinned_iff` identifies the input law with `Matches` when the
  history contains a primitive batch. `pinned? owner` checks for
  that batch and reuses `install?`. Use it at a single site with
  `Standard.Denotation.Whole.site_admitted` even when other jobs
  have no certificates. `pinnedReader` joins the datatype and
  recursive contracts on the same operands. It retains the ordinary
  expression reader and declines installations without a batch.
* [`Inputs.combined p want`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Inputs/Combined.lean)
  uses `Guarded.readerWith` with the actual nominal hooks. It keeps
  the same installation law. The
  [split example](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Inputs/Mixed.lean)
  checks the whole `definitions_snoc` project, including a nested
  match in the client. The ordinary expression reader declines it.
* `solves_iff` characterizes the required table on the prepared
  carriers. The preceding model must interpret data and lists, the
  selected map, the strict pattern views and the inline equations.
  `Written.Capture.meaningAt` reads class and inline symbols in this
  preceding model. These sufficient laws cover the full local profiles.
* `reference_iff` applies when the policy fixes every fresh function
  and none has a saved definition. Under the preceding laws the original
  equations hold exactly when recomputing the fold gives the published
  functions. Fixing only fresh references can leave a dependency free.

[The three-file example](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Inputs/Example.lean)
uses a fixed starting runtime and pinned installations. The kernel checks
every job. Standard's joint theorem gives a unique permitted input table
and a model of the compiled equations satisfying both source contracts
in each target institution. The HOL4 theorem takes a family supply.
No uniqueness of target models or correctness of printed code is asserted.
[The dependency test](../../../Silmaril/Logic/Lem/Recursion/Nominal/Mutual/Whole/Inputs/Tests.lean)
changes only an earlier Boolean. The same recursive table cannot satisfy
both readings of the original `Tip` arm. This is a local variation that
would violate the earlier definition in the complete file.

The pinned `--equations` replay visits every installation and checks the
nominal callback against the 56 expected keys and physical source lines.
It rejects any missing, repeated or unexpected key in the module.
It does not certify unrelated installation kinds or the entire import chain.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Example +Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Tests +Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Mixed
```

## Reproduce

```sh
targets='+Silmaril.Logic.Lem.Datatype.Indexed.Example +Silmaril.Logic.Lem.Datatype.Indexed.Tests +Silmaril.Logic.Lem.Datatype.Indexed.Induction +Silmaril.Logic.Lem.Datatype.Adapter.LibraryTests +Silmaril.Logic.Lem.Datatype.Adapter.Thms +Silmaril.Logic.Lem.Datatype.Adapter.Tests +Silmaril.Logic.Lem.Datatype.Adapter.Standard.Tests +Silmaril.Logic.Lem.Datatype.Tests +Silmaril.Logic.Lem.Datatype.Simple.Thms +Silmaril.Logic.Lem.Datatype.ToHOL.Thms'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
python3 -B tests/lem/datatypes.py
```

The [replay](../../../tests/lem/datatypes.py) fetches Lem at
[`3802cb04b5`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
and accepts a local checkout as its optional argument. It accepts 163 groups
with 178 declarations from eight files, including the entire top-level type
projection of [OCaml Light](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem).
It constructs a value and checks its tag for each of 478 introductions, using
Boolean type arguments, width four and the field points.

The first four groups of
[`basic_type.lem`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_type.lem#L3-L13)
exercise mixed parameters and nested applications. The other two check
the name sections of `t5` and `t6` on accepting and rejecting names.
The replay also accepts `[a-c]`. Adjacent classes such as `[a-c][0-9]`
fall outside the admitted grammar and produce a diagnostic at the original type name. The last two groups
of [the Coq fixture](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem)
and 23 upstream negative snippets must produce the expected diagnostics
through the regular API.
These are regression checks on the type projection in supplied environments.

The [PPC machine type file](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefTypes.lem#L326-L369)
contributes 55 groups, including the 29-field `instruction_instance`.
The replay first elaborates the relation aliases and four imported PPC type
files. It supplies unit carriers for six external library heads. This checks
the datatype constructors independently of library operations.

`Core.consArg` inspects an index directly. Looking up a field in a table
built by `Source.collect` visits each preceding slot once, avoiding the
repeated induction steps of nested `Fin.cases`. `Core.consArg_eq_cases`
and `Source.collect_eq_gather` prove equality of the dependent tables and
of the entire traversal result, including diagnostics. Scanning all slots
can still take quadratic time.

The [standard linker replay](../../../tests/lem/DatatypeAdapter.lean) in the
same command links the original `v/w` group, matches both recursive
edges and calls the function stored in `M`. It also checks 81 regular
groups, 11 record observations and both branches
of the first OCaml Light function. It uses all of
[`basic_typedefs.lem`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_typedefs.lem),
lines 1–309 of OCaml Light and lines 1–11 and 15–29 of
[`record_test.lem`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/record_test.lem).
The client checks the three nested widths in `Basic_typedefs.t32 2` and
recovers the original strings through nullary and n-ary constructor
declarations. The replay supplies empty pervasives interfaces, vector,
integer and string carriers,
and a fixture interpreting numerals as naturals. Sets, arithmetic, recursive
OCaml Light functions and the real pervasives libraries are outside this replay.

The same command links the pinned [Maybe declaration and directives](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L32)
and [binary tree](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/classes.lem#L15-L17)
with a new recursive client. It distinguishes two opposite orders of
the leaves on both profiles. The [record replay](../../../tests/lem/DatatypeRecords.lean)
executes the original PPC write, release-write and barrier builders
and the Cmm flags literal with source dependency slices. The probes
and updates are test clients. These checks exercise values and
diagnostics on selected inputs.

## Reading constructors and records from source

Import [Datatype.Source.Expression.Thms](../../../Silmaril/Logic/Lem/Datatype/Source/Expression/Thms.lean)
for regular, unsized groups. The expression profile is a leaf extension
of [the source judgment](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Defs.lean).
It leaves the existing declaration checker, adapters and default search unchanged.

* `Form gs ns ps` needs only the regular family table, lexical namespace
  and type parameters. A constructor has its original path, canonical
  name, tag and complete substitution. Its arguments use ordinary
  application, so the same rule covers partial application. A path
  split uses `Projects` and a final selection requires a terminal,
  resolved field. The original path stays at the parent.
* A record keeps all located field paths and expressions. An update
  puts the old record first, then the written children in source order.
  `Assignments` permutes their positions into declaration slots. Each
  slot has the declared type and takes either a matching occurrence or
  the old field, with evidence that the field was absent. `plan?` checks
  proposed types without any Core terms.
* `meaning` curries the injection or builds and projects the chosen
  datatype carriers directly. `Layout.injection` observes the fully
  applied constructor at any substitution. `Assignments.written`,
  `retained` and `value_iff` characterize the result by its fields.
* `licensed` uses the installed rules. At a constructor, `published`
  requires the actual lookup and declaration law. `Layout.exposes`
  obtains this from a checked occurrence and a unique allocation.
  `realizes_runtime` derives agreement from that law and the installed
  record operations. For another model, `realizes` uses `aligned` at
  encountered nodes. This requires the named constructor interpretation
  or the reduct to the selected group's model. The surrounding tree
  also needs the ordinary data and list laws. Lexical resolution alone
  gives no interpretation in an arbitrary target model.

The [reader](../../../Silmaril/Logic/Lem/Datatype/Source/Expression/Read.lean)
proposes nodes for the [exact-term reader](lem-expression-reader.md).
`records` recovers the nominal instance from the saved operand or
result type. It compares the rebuilt term with the whole original
spine, including every projection used by a partial update. A complete
overwrite leaves no base in that spine. Supply the base term to
`record?` explicitly and recursively read it, even though it contributes
no field. Request `ctor?` explicitly for the injection semantics.
The ordinary reader tries global references first. A declining
comparator, insufficient depth or unavailable base can prevent recovery.
This is a sound partial reader, with no completeness claim for all Lem
expressions or for indexed families.

[Standard](../../../Silmaril/Logic/Lem/Datatype/Source/Expression/Standard.lean)
supplies the component in a combined policy. Use `Read.Proposer.sum`,
`Licensed.sum` and `Realizes.sum` for mixed children. The
[mixed test](../../../Silmaril/Logic/Lem/Datatype/Source/Expression/MixedTests.lean)
uses a match as a record update and a selector under its pattern binder.
Both Standard selections accept the joint profile. Each profile alone declines.

### Checks and native output

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Source.Expression.Tests +Silmaril.Logic.Lem.Datatype.Source.Expression.MixedTests
```

[Tests](../../../Silmaril/Logic/Lem/Datatype/Source/Expression/Tests.lean)
imports the [pinned Either declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L16-L18)
with a local record and client. The kernel checks the exact two record
trees, the saved `Left` occurrence, agreement with the direct record
meanings, and negative controls. The Boolean sequence `[true, false, true]`
is an executable observation of the designated runtime.

To check the printed terms separately, save the two literals in `files`
under their indicated names and run the pinned `lem -hol -isa either.lem cell.lem`.
Import the generated definitions and use the assertions from the auxiliary
files, negating `path`. Isabelle2026 proves all three with `simp add: root_def`.
[HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f)
proves `seen` and `tagged` with `simp [root_def]` but rejects
`root.either$value.either$flag` during parsing. Printing `root.value.flag`
independently leaves both HOL4 definition scripts byte-identical. HOL4
proves the negation of this unqualified term. There is no HOL4 theorem
here for the original qualified spelling or general printer fidelity.

## Whole declarations and primitive assignments

Import [Datatype.Source.Whole.Standard](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Standard.lean)
to cover a type group in a [typed file](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Files.lean).
The group has no written expression operand. Its unique plan has empty
domain, even for a sized constructor. The declaration still has to justify
the publication and the meanings of its symbols.

* [`checked_match_iff`](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Thms.lean)
  combines the [shared datatype contract and law](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Datatypes.lean)
  with the checked script. This requires policy authorization, provision of the published
  names, and the existing `Adapter.Declaration` for the entire group
  at its lexical scope. The assigned batch fixes formation, parameters,
  referenced heads, member order and the ordinary or sized constructor
  equations. Use `Assigned.binding` for local and exported type expansions.
  The enclosing block retains the original declaration and locations.
* [`row_ready`](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Coverage.lean)
  finds a matching installation at a particular position in a checked
  script. Use `inductive_group` for Standard variants and records.
  For other groups `standard` requires local exclusions of the dedicated
  scalar and machine-word rules. `group` covers the standalone datatype
  policy. `batch` assembles a matching tree when every scheduled job is owned. Other jobs
  need their own evidence. The caller keeps its expression forms and
  handlers and can combine installation contracts with `Contract.union`.
  The optional `reader` extends `Datatypes.reader` to accept inductive
  groups even in modules that also admit dedicated opaque types.
* `Datatypes.law` retains the declaration through **any** later extension.
  [`inputs_restore`](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Matching.lean)
  supplies all primitive inputs from one runtime if the starting
  contract admits it.
  `pinned_iff` characterizes every permitted input when the history
  contains a primitive installation. There is exactly one in that case
  if the starting runtime is admitted, and none if it is excluded.
* [`regular` and `indexed`](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Assignments.lean)
  specify a stronger relation on a fresh table. Every keyed copy,
  including hidden ones, must interpret the corresponding group operation.
  Each adapter primitive batch satisfies this relation at runtime.
  Given an interpretation of the common basis, `regular_basis` and
  `indexed_basis` identify those copies with the corresponding installed
  operations, including unnamed record operations. For an admitted
  old model whose carriers realize the group, the relation
  gives a unique table and a unique model expansion. `supply` proves
  consistency for any permitted inputs to a pinned history containing
  a primitive installation. It uses the same lexical allocation that
  supplies the published constructor equations. Visible lookup equations
  alone need not determine hidden copies. There is no claim that all
  incoming models realize the group or that a native printer preserves it.

### Checked groups and printed signatures

```sh
lake build --wfail +Silmaril.Logic.Lem.Datatype.Source.Whole.Tests
```

The [kernel tests](../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Tests.lean)
cover the [original Either type](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L16-L18)
with a separate nested record, and a mutual group with different
parameter lists. Both Standard selections have actual primitive
installations, exact erasure in link order and unique pinned inputs.
Using the original preparation, the kernel checks rejection of swapped
parameters, reversed tags, reordered fields, an escaped module scope
and a renamed mutual member. It checks the saved scheme of `Link` in
two independent preparations, taking `tree bool` and `tree (bool * bool)`
respectively. Rejection of that specialization change against the first
preparation is an executable test. A second kernel test uses the
extended reader on a variant between a definition and a claim in
`Num`. It still declines the [dedicated scalar](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L123).

For a separate native check, save the literals in `files` and
`mutualFiles` and run the pinned `lem -hol -isa either.lem client.lem node.lem`.
Both provers prove disjointness of `Left` and `Right` and projection
of `Left x` from the constructed record by simplification. Isabelle
uses the generated spelling `value0`. Isabelle2026 rejects `Node.thy`
because mutually recursive types must share their parameters.
HOL4 accepts `nodeScript.sml`, where the argument of `Link` is printed
as `tree`. The installed type is `'a tree -> 'a branch`. HOL4
proves `Link (Tip (0:num)) <> Link (Tip 1)` by simplification. The
source constructor has no parameters and takes only Boolean trees.
Neither native result certifies the original mixed signature.

### Single nominal match operands

[Single.Read](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Read.lean)
exports `collect? inc`, `predicate? inc` and `traversal? inc`.
Each needs a component map from its existing rules to the actual link
policy. `Single.bundle` adds the input law and composes with the other
Whole readers. It checks the entire original layout, imports, publication
and exact saved definition. An overlapping policy or an unrecognized
symbol can make the comparison decline. No exclusive control of
recursive declarations is needed.

[Matrix.Form](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Source.lean)
covers the unique written match of a single monomorphic clause. The
existing `Site` judgments specify a closed grammar for every arm.
The form consequently has no open expression holes. The parameter,
candidate recursive function and optional forwarded argument are locals.
[The direct meaning](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Meaning.lean)
decomposes the original input by the realized datatype isomorphism.
It reads the selected fields, applies the candidate to the specified
children and uses the preceding model's library operations and prior
predicate. The constructor import checks establish schemes. Interpreting
calls to public constructors by the same isomorphism requires the
datatype installation law.

[Matrix.equations](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Thms.lean)
characterizes all solutions by the existing fold or paramorphism. It
requires standard list operations for collection, conjunction and
universal list testing for predicates, or universal list testing for
traversal. The earlier predicate can vary arbitrarily. `Job.runtime_inputs`
and `Job.runtime` discharge the hypotheses for the linked runtime.
For any installation policy, `input_law` entails the saved defining
equation at all admitted inputs. Source uniqueness for the actual
export also requires the prepared carriers and the specified unnamed
fold slot in the preceding reduct. No value of the new function is
assumed. This is a definitional installation, so pinning only fresh
batches at this site would leave its incoming operations unconstrained.

The [kernel fixtures](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Tests.lean)
recover concrete scheduled jobs on both targets from the existing
collector, predicate and labeled-tree programs. Run them with

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Nominal.Single.Tests
```
