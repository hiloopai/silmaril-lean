# Class dictionaries in Lem

[Dictionary operations](../../../Silmaril/Logic/Lem/Classes/Dictionary/Defs.lean) ·
[Instance search](../../../Silmaril/Logic/Lem/Classes/Resolution/Defs.lean) ·
[Resolution laws](../../../Silmaril/Logic/Lem/Classes/Resolution/Thms.lean) ·
[Dictionary passing](../../../Silmaril/Logic/Lem/Classes/Passing/Defs.lean) ·
[Parsed declarations](../../../Silmaril/Logic/Lem/Classes/Source/Defs.lean) ·
[Scoped resolution](../../../Silmaril/Logic/Lem/Classes/Link/Defs.lean) ·
[Worked example](../../../Silmaril/Logic/Lem/Classes/Examples.lean)

## Qualified schemes

A `Class` identifies a resolved path and an ordered list of methods. Each
method has a [Core](lem-core.md) type over the single class parameter.
A `Requirement` pairs a class with a quantified parameter. A `Goal` pairs
the class with an instantiated monotype. Class equality compares the entire
descriptor. Classes with identical field types and different paths remain
distinct even though their dictionary representations have the same Core type.

`Qualified.lower` prepends a curried dictionary argument per requirement,
in order. `Qualified.subst_lower` shows that specializing this scheme gives
precisely the instantiated argument types and result. `Qualified.apply`
builds an intrinsic Core application. A dictionary is a right-associated
product of the methods with a Boolean terminator. This is a representation
choice for Lem's generated records. `Dictionary.project_pack` proves that
each method projects to its original value when the supplied product
operations have the standard Core interpretation. `Qualified.eval_apply`
uses the Core curried-application law for any model. There are no axioms for
equality, ordering or agreement of distinct instances.

## Overlap, defaults and search

The reference is [reMs Lem at 3802cb04](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd).
The relevant operations are [header checking](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3310-L3362),
[registration and selection](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1014-L1091)
and [residual constraints](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1841-L1873).

1. A table entry supplies a valid `Profile` and a Core symbol for its
   dictionary factory. The ordinary head is a constructor applied to
   distinct variables covering all quantified parameters. The default head
   is the single variable. Explicit constraints exclude duplicates and
   inline classes. `Source.headShape` checks the original syntax, including
   the flat tuple restriction and nominal constructor lookup. Core encodes
   wider tuples by right-associated products. The generated module uses
   the full tuple arity. At use sites this representation does not
   distinguish a flat triple from a pair with a pair on the right.
   The file adapter retains operand grouping during dictionary search
   when the Core type alone is ambiguous. See the restrictions below.
2. `register` prepends the entry. It returns the previously selected
   ordinary entry for an override warning, if applicable. An old default
   does not trigger that warning. There is no specificity sort.
3. `resolve table depth goal` returns `.found evidence`, `.missing` or
   `.exhausted`. At a bare parameter it emits a requirement. For a rigid
   goal it tries candidates **newest first**, including defaults in that
   same order. [First-order inference](lem-inference.md) matches the header
   against the rigid wanted type. Concrete prerequisites must succeed
   recursively. A missing prerequisite permits trying the next candidate.
4. `Evidence.requirements` lists the abstract prerequisites.
   `Evidence.build` uses supplied Core terms for them, then applies the
   exact factories recorded in the evidence. `synth` combines both steps.
   An unavailable parameter dictionary does **not** restart candidate search.

A conditional default can ask for the same type in another class. Cycles
are possible. This implementation limits the depth of rigid goals. Exhaustion
propagates without skipping a candidate. The caller may retry with a larger
budget. Use `resolve` to distinguish exhaustion from a missing instance.

## Resolution theorems

`Derivable` is finite Horn derivability with abstract leaves.
`Selected` requires a derivation at every child and excludes any earlier
candidate with derivable premises. Neither relation calls the resolver.
`Builds` describes dictionary construction from a given environment.

- `matchArgs_eq_some_iff` characterizes one-way matching by equality
  after Core substitution, assuming every quantified parameter occurs.
- `resolve_selected` and `resolve_missing` certify a hit or a miss.
  `Selected.unique` applies to one **fixed ordered table**.
- `Evidence.build_isSome` requires exactly the residual dictionaries.
  `synth_sound` produces selected evidence and a construction derivation.
  `resolve_iff` and `synth_iff` require that search did not exhaust its
  budget. They give no termination bound for arbitrary defaults.

There is no global coherence or assumption that a table extension preserves
previous choices. Numeric parameters, symbolic length constraints and
target-specific class transformations are outside this fragment.

### A sufficient search depth

The [bound](../../../Silmaril/Logic/Lem/Classes/Resolution/Bound/Defs.lean)
and its [laws](../../../Silmaril/Logic/Lem/Classes/Resolution/Bound/Thms.lean)
apply to the existing resolver. `resolve_of_class_order` shows that two
tables with the same ordered entries for each class produce identical
results at every budget. This includes repeated entries, nested factory
identities, misses and exhaustion. It models the ordering of the pinned
compiler's [per-class lists](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1014-L1091)
on resolved, normalized goals.

Assign each class a rank in `Fin N`. The decidable `RankedDefaults rs rank`
requires each prerequisite of each **default** to have lower rank than
the default's class. Ordinary instances may raise the rank. Every
quantified parameter occurs in their rigid heads, so an ordinary step
consumes at least one constructor along a path in the wanted type.
For a parameter goal, `Search.bound rank g` is zero. For a rigid goal
of height `H` and rank `r`, it is `(H - 1) * N + r + 1`.
Height counts rigid constructors along the longest path, including
nominal type arguments. The bound measures recursive depth. It does
not bound the number of candidates tried.

- At or above this bound, `RankedDefaults.decides` rules out exhaustion.
  `derivable_iff` characterizes a hit by finite Horn derivability.
  `resolve_iff` and `synth_iff` characterize the ordered evidence and
  its construction with the given parameter dictionaries. `registers`
  identifies the override warning at the new head. It needs the
  ranking only for the preceding table.
- Given a `Grouping.Table`, `Table.ranked` transfers the ranking and
  `Table.choose_isSome` decides derivability **on the indexed table**.
  Compute the bound on the shape key. `Grouping.Choice.complete`
  recovers the exact restored evidence at the erased type.
- In the pinned libraries, assign rank one to
  [`Basic_classes.OrdMaxMin`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L246-L250)
  and [`Map.MapKeyType`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L44-L50),
  and zero to the others. Their default prerequisites are `Ord` and
  `SetType`, respectively. The `Eq` and `SetType` defaults have no
  prerequisites. A client adding defaults must check its own table.

The rank condition is sufficient. A cycle elsewhere in the table
need not affect a particular lookup. For an actual blocking case,
`resolve_self_prerequisite` proves exhaustion at **every** depth if the
first entry matches a rigid goal and its first prerequisite repeats
that goal. The [kernel tests](../../../Silmaril/Logic/Lem/Classes/Resolution/Bound/Tests.lean)
include such a table with an older ordinary derivation. Pinned Lem
accepts the following declarations on HOL4 and Isabelle.

```lem
class (C 'a) val test : 'a -> bool end
instance (C bool) let test x = x end
default_instance forall 'a. C 'a => (C 'a) let test x = false end
```

Adding `let later = test true` overflows the reference compiler's
stack on both targets with OCaml 5.3 and `OCAMLRUNPARAM=l=128k`.
The bounded resolver never falls through to the older instance.
These results leave Standard's configured budgets and [time of
dictionary insertion](#when-to-insert-dictionaries) unchanged.
They do not assert equivalence with all phases of the reference compiler.

## From declarations to executable definitions

The [linker](lem-elaboration.md) can supply a class lookup and resolve
expressions to `Inference.Expr (Classes.source F)`. This fragment tags each
global as plain, qualified or a class method. Its symbols carry ordinary
rank-one schemes for inference. The backend emits terms over `F`, where
qualified symbols take dictionaries and methods use product projections.
No interpretation of a method at types lacking an instance is needed.

| Entry point | Result |
| --- | --- |
| `Source.readClass`, `Source.method?` | A class with a canonical path and a proof of `ClassOf`. A primary or ASCII name selects a field only when exactly one method is visible under that name on the chosen target. |
| `Source.signature` | The checked plain scheme and ordered requirements over the *same* list of parameters. Numeric constraints survive removal of the class prefix and are rejected by type formation. |
| `Source.readInstance` | A valid profile and normalized method bodies in class order. `InstanceOf` requires exactly one binding per primary name, independent of the binding order. |
| `Backend.check`, `Backend.infer` | A closed Core definition at a given or inferred qualified scheme. Inference deduplicates the residual requirements. A declared prefix can contain additional requirements. |
| `Backend.factory`, `Source.ParsedInstance.factory` | Each method checks at its specialized type with just the prefix dictionaries and preceding instances. The result builds the entire dictionary. The source entry point takes a body-lowering callback. |
| `Source.ParsedInstance.install` | Given the factory body and a fresh key, a table over `Elaboration.World.extend` and an optional override warning. `Backend.map` and `Symbol.map` transport existing references through other signature extensions. |

For an already typed expression, `Backend.translate` takes a type-preserving
renaming and a lookup of dictionary binders. A lambda shifts both lookups.
At a global reference, the very same type arguments instantiate the result
and the class constraints. `Backend.requirements` computes the residual
prefix at those use sites. `Backend.close` inserts and abstracts the
dictionaries of a declaration in prefix order.

Use `Source.readClassIn`, `signatureIn` and `readInstanceIn` with a
linker namespace for nominal types. The shorter names above use the
initial type namespace. `Link.qualified?` verifies the lowered scheme at
a canonical key. `Link.resolve` uses the common annotation-free resolver
over `Link.view`, with a caller-supplied lookup of tagged symbols. This
view preserves plain globals. Its model fields for overloads are filled
with the carriers' distinguished points solely to satisfy the type of
the resolver. These fields have no role in dictionary semantics.

The source reader uses the linker's type and binding rules. The caller
owns visibility across modules, class/type and global name clashes, target
selection and canonical keys. This reader supports plain, untargeted instance
bindings in the preceding environment. In the pinned typechecker,
[an instance binding does not change the lexical environment](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2512-L2585).
Earlier methods in the same instance are therefore out of scope. The examples provide
explicit tables of visible globals to the shared resolver.
Compare the reference rules for [class methods](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2330-L2378),
[instance bodies](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3370-L3466)
and [specifications](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1772-L1795).

## Elaboration theorems

[Passing laws](../../../Silmaril/Logic/Lem/Classes/Passing/Thms.lean) ·
[Source laws](../../../Silmaril/Logic/Lem/Classes/Source/Thms.lean)

- `Translates` follows the intrinsic term constructors. Its global rule
  requires `Selected` and `Builds` for every inserted argument.
  `Implements` and `ImplementsInstance` additionally relate the input to
  the erased plain term and specify the abstraction of the resulting body.
- Successful checking, inference and factory construction satisfy these
  rules. `translate_iff`, `check_iff` and `factory_iff` give the converses
  when the relevant instance searches do not exhaust their budget.
  Checking requires the plain signature to determine the entire intrinsic
  term, including all hidden type arguments of each method.
- After successful inference, `infer_plain_principal` characterizes all
  plain typings. At this **fixed plain scheme and ordered table**,
  `infer_minimal` says an implementation exists exactly for valid prefixes
  containing the inferred requirements. `infer_check_iff` recognizes each
  such implementation. Specializing the type can change the chosen instances.
- `ImplementsInstance.eval` equates every field of the applied factory with
  the corresponding translated method under the supplied dictionary values.
  It assumes the backend's data symbols have the standard Core model.
  `ParsedInstance.factory_sound` also transports any independently proved
  relation between the callback's source inputs and resolved outputs.

The [scoped laws](../../../Silmaril/Logic/Lem/Classes/Link/Thms.lean)
`Link.check_lowers` and `infer_principal` give the common linker's
`Lowers` and `Principal` judgments for the very term translated by
dictionary passing. `Link.factory_sound` proves that all the method
bodies satisfy `Elaboration.Resolved` when using this resolver. It needs
no external callback-correctness premise.

## Meaning of an overloaded expression

The [interpretation](../../../Silmaril/Logic/Lem/Classes/Interpretation/Defs.lean)
takes one model of the **executable** signature. `Evidence.interpret` applies
the selected factories directly to dictionary values. Abstract leaves read
a partial assignment. `Denotes` specifies source values compositionally,
requiring `Selected` evidence at each global. A method reads its field from
the resulting value. A lambda must satisfy its body rule on every input.
This relation uses neither the translation algorithm nor the emitted terms.

The [semantic laws](../../../Silmaril/Logic/Lem/Classes/Interpretation/Thms.lean)
apply at arbitrary type assignments and supplied dictionary values.

- `Builds.interpret` relates factory application in Core to direct evaluation
  of an evidence tree. `Denotes.unique` gives at most one result for fixed
  model, ordered table, type and term environments, dictionaries and typed input.
- `Translates.eval_iff` identifies that result with evaluation of the emitted
  Core term if the data symbols have their standard interpretation.
- `Implements.denotes` and `ImplementsInstance.denotes` recover the source
  typing and meaning of each closed definition or factory field. They apply
  to successful checks by the corresponding soundness theorems.

There is no model of unconstrained source methods in these theorems. Even
at a single carrier two supplied dictionaries may give different answers.

## Standard file linker

[Hooks](../../../Silmaril/Logic/Lem/Classes/Adapter/Defs.lean) ·
[Installation rules](../../../Silmaril/Logic/Lem/Classes/Adapter/Declaration.lean) ·
[Theorems](../../../Silmaril/Logic/Lem/Classes/Adapter/Thms.lean) ·
[File tests](../../../Silmaril/Logic/Lem/Classes/Adapter/Tests.lean) ·
[Library integration](../../../Silmaril/Logic/Lem/Classes/Adapter/Integration.lean)

Use `Classes.Adapter.rules t` and `Classes.Adapter.adapter t D` at the
target and type interpretation of the other components. The adapter works
with `Elaboration.Adapter.combine` and `Elaboration.linkAfter`.
`Classes.Adapter.hooks inc` takes a component with the rule inclusion and
typed note projection. No prepass, extra primitive or class model is needed.

```lean
import Silmaril.Logic.Lem.Classes.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Defs
open Silmaril.Logic.Lem

def sample : Elaboration.Sources := [("sample.lem", "
  class (Keep 'a) val keep : 'a -> 'a end
  instance (Keep bool) let keep x = x end
  val again : forall 'a. Keep 'a => 'a -> 'a
  let again x = keep x
  assert use : again true")]

#eval ((Elaboration.linkSourcesWith _ Core.TypeModel.unit
  (Classes.Adapter.adapter .ocaml Core.TypeModel.unit).hooks sample).toOption.map
  fun b => b.development.claims.map Elaboration.Claim.run)
-- some [true]
```

A class reserves a type name. Each active method has one Core selector
and optional ASCII spelling of the same canonical key. An instance
checks every declared field at its specialized type in the preceding
scope. Its private factory packs only the [selected fields](#target-specific-methods).
The additional names used to check inactive bodies have no runtime value.
A constrained `val` registers the **lowered** pending signature and a
typed note retaining the original scheme, parameter names and requirements.
The body can use the primary or ASCII name, as in
[`Set.notMember`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L133-L134).
`primary_eq_iff` characterizes redirection to a different name. The
spelling must be a declared alias, its visible key must be local and
the corresponding specification must still be pending. Direct checking,
mixed checking and retranslation use that same primary key.
Planning uses source scopes. Installation rechecks the proposal against the
class descriptors frozen at their declarations. A missing definition or
a mismatch, including one caused by shadowing during planning, is an error.

Abstract goals need supplied dictionaries. Rigid goals use all factories
registered by preceding jobs, newest first. The pinned
[file driver](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L413-L437)
filters the file's module names and carries the instance table forward.
[Leaving a submodule](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml#L209-L227)
also retains its registrations. An instance in an earlier, unimported
file can satisfy a goal without bringing any of that file's source
names into scope. `Inventory.visible` is an optional lexical report.
Use `inventory` on the **preceding** component history for checking
and for override warnings.
The [reference](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3348-L3372)
checks for an override and generates an instance module name from the
class and type head. The adapter checks collisions with earlier instances
and module names in the same scope. `Classes.Adapter.overrides` reads
warnings from `inc.readNotes`. Each associates the new factory key with
the previously selected ordinary profile. The factory itself is private.

[The history laws](../../../Silmaril/Logic/Lem/Classes/Adapter/History/Thms.lean)
connect the component notes to the executable resolver.

- `inventory_factories` retains just the registrations, in order.
  `Installed.load` proves that valid profiles with the indicated
  typed symbols suffice to load the exact table. `Installed.registrations`
  relates each class's ordered keys to its actual typed factories.
- `resolve_history` gives identical evidence at every depth in a
  fixed world if each class's ordered key/profile list is unchanged.
  The premise covers classes used by recursive prerequisites.
- With ranked defaults and enough depth, `RankedDefaults.root_iff`
  characterizes selection by a rigid goal, a match with finitely
  derivable prerequisites and no earlier such candidate.
  `RankedDefaults.swap_changes` proves that exchanging two distinct
  viable entries at the front changes the search result. The entries
  may return equal values.

The [source scheduler](../../../Silmaril/Logic/Lem/Scheduling/Priority/Defs.lean)
moves missing dependencies ahead of the blocked file and resumes that
file before later independent providers. Check `development.order`
when supplying independent files with overlapping instances.
[History.Tests](../../../Silmaril/Logic/Lem/Classes/Adapter/History/Tests.lean)
checks both orders, nested modules, a reexport, a conditional default
and a private method. A provider scheduled after an otherwise
unsatisfied call cannot rescue it. Use `-no_dep_reorder` in Lem on an
already topological sequence to compare cutoffs. Different valid
schedules need not agree.

In the [reference matcher](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L968-L999)
two tuple heads must have the same arity. At registration the source
head must be flat. `Profile.Valid.parameters_perm` shows that its
parameters occur exactly once. `overlapTable` retains the matching
tuple arity when searching for the prior instance. The new table
still contains every registered factory. `Reports.previous` recovers
an actual earlier key and symbol of the same class, excludes defaults
and rules out cross-arity tuple warnings.

At an expression use the shared Core representation right-associates
products. The pinned compiler distinguishes a triple from a pair
whose right component is a pair. With a method returning false on pairs
and true on triples, a pinned test returned true on `(true,true,true)`
and false on `(true,(true,true))`.

The [file adapter](../../../Silmaril/Logic/Lem/Classes/Adapter/Keys.lean)
uses the canonical **plain** scheme before adding dictionary arguments.
Method and qualified specification keys come from the original type in
the declaring namespace. Both spellings recover the same canonical key.
An unsigned binding can retain the grouping of its tuple formals.
A forwarding definition such as
[`tripleGreater x y = tripleLess y x`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L370-L382)
can reuse an earlier interface when it permutes names with their
respective domain types. `InferredNote` requires the original binding
and scope. `SchemeAt.unique` fixes the key at one plain scheme and
canonical name in a given namespace and class inventory.

When a concrete call needs source grouping, the enclosing policy checks
each original operand. The shared `Elaboration.Shape` reader uses the
same local keys and source symbols as class resolution. It can use signed
imports, local binders, agreeing annotations, nonempty lists and
polymorphic call results. An annotation cannot override conflicting
grouping. `Shape.specialize` requires one substitution for **all**
operand domains. The parameter may occur directly, inside a constructor,
or in several domains. Lowering each parameter and the residual result
must agree with the Core instance. For example, specializing `bool * 'a`
at a pair still gives a tuple with two components. If an ordinary
function consumes a qualified expression, `DomainAgrees` checks
the argument against the original arrow in the same source view.

Signed definitions and factory fields pass the expected key to the
composed checker. For a bare alias or partially applied comparator,
[`Forwarded`](../../../Silmaril/Logic/Lem/Classes/Adapter/Interfaces.lean)
can establish the grouping in advance. It requires the visible symbol,
its plain scheme key, unambiguous type arguments and supplied domains,
and exactly the expected grouped result. The original body still has
to typecheck. `Hooks.installKeys` and `Hooks.expressionKeys` are part
of the ordinary Classes adapter.

A receiver can determine an overloaded operand's whole type. For example,
in [`Leaf consistent_hb`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L1084-L1095)
the declared payload of `Leaf` contains a triple. Its Core representation
also represents a nested pair. `referenceApp` checks the receiver as a
child of the enclosing policy and reads its source arrow. For a bare
overloaded name, possibly qualified or parenthesized, it then specializes
the plain scheme against the whole domain, including any repeated type
parameters. A name shadowed by a local stays on the ordinary path.

[`KeyedReference`](../../../Silmaril/Logic/Lem/Classes/Adapter/Reference.lean)
requires the original name and lexical resolution, the receiver's grouping,
the declared or inferred scheme, the installed factory table and each
dictionary choice. `KeyedReference.domain_iff` characterizes **all**
substitutions matching that domain before erasure. In a world with rules
enabled, `KeyedReference.denotes` identifies the unique value of every
dictionary by direct interpretation of the selected factory tree. At
every type and local assignment the generated application supplies the
original symbol's meaning at those values to the checked receiver.

This rule needs a known receiving arrow and a source key for it.
It does not infer a grouping from an ambiguous carrier or from a
dictionary that happens to exist. Calls on partially applied
overloads use the other application rules. For unsigned ordinary
exports see [source scheme preservation](lem-patterns.md).

At a [numeric family call](lem-numeric.md#tuple-grouping-in-numeric-calls),
`Numeric.Adapter.Constrained.choose` can recover the original tuple
keys from the operands and select the corresponding dictionaries.
`Standard.Linked.specializeQualified` supplies only Core types to
`insert`, which rejects ambiguous constrained parameters. The stable
branch of `prepare` applies the same test to a size-independent goal
inside a numeric body. Its varying branch admits only a sized nominal
head with a prerequisite-free default. `Classes.Adapter.Specialization`
checks these boundaries and evaluates calls on a pair, a nested pair
and a flat triple. The low-level
Core resolver still operates on binary products when used directly.

`Grouping.Table` indexes each flat tuple instance by its arity,
using a private rigid head for arities above two. The index lives only
in search. `matching_arity` rules out matches between different
arities, and `Table.origins` recovers the ordered original entries.
`Restores` requires the very same factory symbol and child positions
throughout the evidence tree. It rechecks each factory's Core arguments
without a second search. `Choice.unique` fixes the entire tree for an
ordered table, shape and Core goal. `ChosenAt.selected_tree` extends
this identity to every substitution satisfying the same operand keys
and result constraint at the declared interface. `ChosenAt.eval_iff`
identifies the generated dictionary's value with the direct interpretation
of that tree in any model. `KeyedApplication.denotes` recovers the
canonical symbol, dictionaries and ordered operand evaluations in an
enabled world at the supplied grouping judgment and local keys.
The [source tests](../../../Silmaril/Logic/Lem/Classes/Adapter/KeyTests.lean)
exercise both targets and reject conflicting declarations and calls.

### Reusable keys for typed clients

[`Lem.TupleShape`](../../../Silmaril/Logic/Lem/TupleShape/Thms.lean)
imports only the Core and numeric type languages and its own proofs.
`Key a` contains a valid type key and proof that `lower` gives the
carrier `a`. `tuple` builds a key from a list of type keys. Two
components use a binary product. Three or more use the private
`tupleHead`. Shorter lists fail `valid_tuple`. `lower_tuple` gives the
right-associated product of the lowered components.

`Ordinary` excludes the reserved name `#tuple` at every nominal
node regardless of module path, origin or arity. `key_iff` proves
that exactly those carriers can have a certified key. A constructor
with that name cannot enter through a generated or imported type.
Only an exact tag with an empty path, no size slots and at least
three type slots can occur inside a valid key. `lower_named`
preserves every ordinary nominal head and all its sizes.

Use `Key.subst` to specialize the key **before** erasing grouping.
`Symbolic.Key.ofCore`, `.subst` and `.erase` do the corresponding
operations on numeric types. The commuting equations `lower_subst`,
`Symbolic.lower_subst`, `.lower_ofCore` and `.lower_erase` hold for
every assignment. `ofClear` recovers a key from an unambiguous
carrier and `Key.eq_of_clear` proves its uniqueness. In general
several keys lower to the same carrier. A client must justify its
choice from the source, even when it can construct a `Key`.

`Classes.Grouping.Observed.carrier` supplies both key obligations
for source operands. `index_carrier` does the same for indexed
instance heads with ordinary original carriers. `Table.restorable`
and `Table.restore_isSome` prove that any tree selected from an
indexed table survives restoration at the lowered goal. No bound on
search or assumption of successful restoration enters these laws.

### Grouping on original typed expressions

[`Reconstruction.Shape.Typed`](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Typed.lean)
refines the ordinary source typing rules with one key per type. Its inputs
are canonical names, schemes, their source keys and the local scope.
[`Tracks`](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Defs.lean)
checks the same constraints on the shared `Reconstruction.Expression.Tree`.
It uses the **particular** global reference and all its Core arguments.
An application agrees on its domain, an ascription uses the original
type syntax, both branches agree, and a let pushes the RHS key at the
nearest index. A tuple flattens only the synthetic tail introduced by
the ordinary n-ary rule. A written tuple in the last position stays a
single component. A clear result never excuses a conflicting child.

The [shape theorems](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Thms.lean)
separate three questions.

* `Typed.erase` forgets grouping. With the registered schemes,
  `typed_iff_source` characterizes exactly the located expressions
  admitting a tracked tree. `typing_loses_shape` gives a closed
  conditional whose ungrouped typing has **no** such refinement.
  `collision` and `no_decoder` show why even the entire typed Core
  term and its carrier cannot recover the key.
* `Elaboration.Shape.TypeOf.unique` fixes grouping for the same
  annotation and lowered carrier, including nominal arguments,
  numeric slots and aliases that repeat or omit parameters.
  `Tracks.unique` gives at most one result key for a fixed tree and
  local keys under [`Rigid`](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Determination.lean).
  For example, a rigid operand suffices if the global's unspecialized
  scheme is clear and its first domain contains every parameter.
  Bare polymorphic references, unannotated binders and empty lists
  can admit several refinements. A missing ambiguous local key cannot
  fall back to an earlier binder.
* `Tracks.grouping` gives the existing `Elaboration.Shape.Of`
  judgment from an ordinary tree using `sourceScheme`. The
  `VariableBinders` premise excludes collisions with constructor
  names at the tree's binders. `move_iff` and `weaken_iff` preserve
  and reflect keys under capture-free changes of scope on subtrees
  without extensions. An extension's `Rule` constrains the original
  site and the ordered keys and scopes of its children. `mapForms_iff`,
  `left_iff` and `right_iff` transport those constraints across
  combined profiles. Extensions must supply their own rules.

The [class bridge](../../../Silmaril/Logic/Lem/Classes/Grouping/Typed.lean)
uses the existing `Spine`, `Domains` and `Fits`. For a plain named
call with an unshadowed head, `typed_iff_call` gives necessary and
sufficient constraints over all original operands, in order.
`Specialization.agreed` fixes the arguments and residual of every
compatible fit when the solver supplies a determined specialization.
`KeyedApplication.grouping` discharges the adapter's input judgments
from tracked ordinary operands in its public view, retaining the
same term and premises. `Tracks.choice_unique` gives equality of
the full restored evidence at a rigid operand in a fixed table.
`Choice.root_matches` and `Choice.source_width` exclude a mismatched
tuple factory even if it has higher priority. These results do not
prove completeness of the executable readers or agreement of all
overload resolution with the upstream compiler.

The [regression](../../../Silmaril/Logic/Lem/Classes/Grouping/TypedTests.lean)
moves a tuple boundary without changing the four Boolean leaves.
[Upstream matching](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L969-L999)
compares the immediate arity. Under two levels of type aliases, a
polymorphic identity, a shadowing let and a conditional, the pinned
compiler and both Standard targets give the following results in
either declaration order.

| Source type | With both instances | With only the pair instance |
|---|---|---|
| `bool * bool * (bool * bool)` | `true` | rejected |
| `bool * (bool * bool * bool)` | `false` | `false` |

Bare search chooses whichever head comes first for both. The
regression proves this with kernel reduction and exercises the
parsed calls and conflicting annotations and branches with `#guard`.
The [scope test](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Tests.lean)
proves that `let x = keep y in if true then x else y` has exactly
the key of `y` for arbitrary equal-carrier keys of the outer locals.

```sh
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Shape.Tests +Silmaril.Logic.Lem.Classes.Grouping.TypedTests
```

### Classes share the type namespace

The [reference checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3296-L3311)
registers the class path in the same environment as type constructors.
For example, after `open import Base` and `type C = bool`, an
instance of the imported class must use `Base.C`. Plain `C` is
a type abbreviation. Reversing the declarations can hide the
unqualified type while leaving `Base.C` available as a type.

`Publication.typeReservations` introduces the spelling.
`Symbols.typeReservations` retains the spelling and canonical key
through module aliases and reexports. The complete source metadata
remains available to check declarations, including those hidden by a
later open. Class lookup consults the current reservation before
reading the frozen descriptor.

The [name laws](../../../Silmaril/Logic/Lem/Classes/Adapter/Names/Thms.lean)
give the exact rule for each spelling. `overlay_slots` takes the class
key, nominal head and type binding together from the incoming
namespace whenever it supplies any of them. It specializes
[`Namespace.overlay_typeSlots`](../../../Silmaril/Logic/Lem/Resolution/Modules/Thms.lean)
to class lookup. `qualified_slots` keeps
qualified lookups intact when the first module name is unchanged.
`installed_slots` identifies both visible and exported bindings of a
class. `lookupClass_iff` requires a reachable module, its reservation
and the first matching canonical descriptor. The
[Standard tests](../../../Silmaril/Logic/Lem/Classes/Adapter/Names/Tests.lean)
cover both directions, a reexport and opposite open orders in nested
scopes on HOL4 and Isabelle.

### What a successful link guarantees

- `declared` covers every class, instance and explicitly constrained
  specification in the original files, including nested modules.
  `declaredIn` for a shared policy requires `Governed` on that node.
  Competing direct or premise-bearing rules must imply the class rule.
  `reachedIn` covers individual installation jobs, including value bindings.
  `discharged` gives final lookup at the lowered type of a registered spec.
- `Installs.read_step` says the installing component recovers the new
  note followed by exactly its previous notes. `read_record` includes
  the optional inferred key before the declaration note. The policy rules quantify
  over a recovering embedding into the actual log. The concrete hooks
  use the same component throughout. `Installed.unique` and `Reports.unique`
  fix the symbol table and override report for a given inventory.
- `Projections.lookup_eval`, `Defines.installed_denotes` and
  `Constructs.installed_denotes` relate the actual symbols to their field,
  source body or source method after any later linker extension.
  `Expression.denotes` identifies evaluation with `Denotes` for arbitrary
  locals. All use the standard data interpretation certified by the linker.
  These theorems impose no algebraic law on a class.

Explicit signatures and instance methods use the shared typed checker
for source annotations. Implicit constraint generalization uses the
annotation-free resolver. In ordinary expressions a mixed application
can obtain an argument from another component and use its type to check
an overloaded head. The library test exercises this path on UTF-8 strings
at both prover targets. If a qualified body or factory needs a component such as the
pattern or literal checker, `StepRule` uses the common linker's
declaration premises. Each body is checked in the preceding scope
under the declared parameters and typed private dictionary locals.
`dictionaries` identifies a local by canonical class path and rigid
parameter index and checks its Core type. New binders can shift its
position. `Mixed.realizes` recovers the checked premises and shows
that applying the installed definition, or projecting each factory
field, gives the evaluation of the corresponding child at those
dictionary arguments. It requires the premises certified by the
linker, an enabled data model and any subsequent extension.

To infer definitions like `pairLess`, `propose` splits simple tuple formals,
uses the existing unifier and class requirements, and groups the
resulting argument types again. For a partial application such as
`let indirect = via (<)`, the formal list is empty. The inference-only
`hintWorld` also exposes the schemes of ordinary names reserved by
other components. This lets the unifier see the types of the Boolean
operators in `pairLess` even when their uses require checked expansion
of the target replacements from `Bool`. The shared checker checks the
**original** syntax under that proposal. The principal and minimal
scheme results apply to the direct resolver fragment. For the mixed
fragment the guarantee is checking and evaluation at the proposed
scheme. Recursive constrained declarations and constraints on symbolic
lengths need separate policies.
The adapter inserts dictionaries eagerly, as described below.

For leading structured parameters, [`Structured.collect`](../../../Silmaril/Logic/Lem/Classes/Adapter/Structured/Defs.lean)
uses the shared pattern constraint visitor. It reserves domains in
source order. Only distinct named binders enter the body scope,
nearest first. Body inference starts after the last pattern variable.
The solver generalizes the whole arrow, including wildcard positions
and unused inputs. It declines if any hidden type argument would
depend on a variable absent from the arrow. The separate
[`Structured.Written`](../../../Silmaril/Logic/Lem/Classes/Adapter/Structured/Keys.lean)
judgment records tuple arities through nested patterns. The interface
checker verifies key validity and exact lowering. A name or wildcard
cannot supply missing grouping.

For example, [Cmm.consistent_hb](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L1084-L1085)
takes one triple. Its first two components have independent types.
Its third is a list of strings paired with relations on a third type.
Both `Eq` and `SetType` constrain that third parameter. Parameter
numbering follows first occurrence in the arrow, so it may differ
from Lem's printed variable names. The cons and string patterns are
refutable. The default policy still requires coverage.

For a [solved problem](../../../Silmaril/Logic/Lem/Classes/Adapter/Structured/Thms.lean),
`Solved.instances` characterizes every specialization by unifiers
of the combined equations. `Solved.typed` and `Solved.term_exists`
give typed recovery in the proposed scope. `Solved.determines` shows
that agreement on the arrow fixes every global argument and lambda
domain in the recovered body. `infer_exact` characterizes dictionary
translation of that body in the given ordered instance table by
availability of its residual premises. Sorting preserves membership.
These laws apply to the inference tree. The mixed rule still checks
the original binding, including grouping and the active coverage
policy. Annotated, record, vector and numeric patterns stay with
their existing policies.

[Show_extra.stringFromSet](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show_extra.lem#L22-L23)
needs the constraint of `Set_extra.toList` and contains two string
literals. `proposeWith` can reach scalar literals through applications,
infix operators, grouping, tuples, lists, conditionals, simple local
bindings and ordinary lambdas. The composed
checker must supply a closed monomorphic reference at that literal.
`Elaboration.Synth.monoRef` retains its source derivation. Only the
reference enters the inference tree. There is no synthetic global
name. Unresolved numerals and unsupported binders still need other
inference rules or explicit signatures.

The unsigned [relation formatter](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show_extra.lem#L25-L36)
tests a restricted universal inside a conditional. After ordinary
inference declines, `Elaboration.proposalTree` can constrain a list
or set domain and a predicate over its elements. The domain sees
the preceding scope. Later domains and the Boolean predicate see
the new name. Universal and existential restrictions have the same
type constraints. The anonymous symbols for these constraints are
confined to a separate fragment. Only the inferred scheme and
dictionary requirements reach the original body checker.

[`Restriction.proposal_iff`](../../../Silmaril/Logic/Lem/Elaboration/Resolve/Restriction/Thms.lean)
characterizes typed reconstructions of this input in terms of the
two children. The inference route handles simple variables under
compound expressions, including the body of a function with at
least one parameter. Grouping alone does not turn a bare quantifier
into a nested expression. Unbounded binders and pattern restrictions
remain with other policies.
`Classes.Adapter.RestrictionTests` checks both polarities, shared
binder scope, method shadowing and the need for full predicates over
arbitrary sets.

[Cmm.inj_on](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L128)
has two nested restricted universals as its entire function body.
The [kernel fixture](../../../tests/lem/examples/Injectivity.lean)
links this declaration with the original Eq header and Boolean implication
in three reduced files. On either selection, with full predicate
quantification, `preserves` characterizes the actual export for
arbitrary dictionaries. If each first method decides equality on its
carrier, `inj_on_iff` identifies the result with injectivity of the
argument function on the given set. The carriers may differ and the
set need not be finite. The fixture does not check the rest of Cmm.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/lem/examples/Injectivity.lean
```

To compare the slices and both inferred signatures with a built
checkout of the pin, insert `--run` before the filename and append
`"$LEM"` after it.

Run `python3 -B tests/lem/library/strings/verify.py "$LEM" standard`
with the pinned checkout. The mathematical probe links the intact
`Show_extra` using selected import declarations. In
`stringFromRelation` the formatter takes a pair of elements of the
same type and the input is a set of such pairs. The compiler's
`-print_env` lists `Eq` followed by `SetType` on that element type.
Lem [enumerates an ordered set of residual constraints](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1892-L1898).
The nested predicate fallback orders requirements by module path,
class name and inferred parameter index. `orderedRequirements_eq`
proves equality to the stable merge sort even when the kernel reduces
a short list directly. `orderedRequirements_perm` ensures it
preserves every requirement. Declared signatures retain
their written order. Other inference routes keep their existing order.

The same binding rules cover the unrestricted
[`let lem_transform cardinal = Set.size`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L131-L138).
The [reference checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2498-L2508)
rejects target options on such a binding. An unsigned mixed definition
must expose all its type parameters in the plain result scheme.
`Destination.unsigned_unique_args` proves that equal instantiated
types fix the same type arguments, given the original binding and no
pending specification. `Adapter.ProposalTests` checks dictionary
forwarding through a nested module, a changed output string, a missing
instance and invalid declarations.

### Qualified images of pairs

The [PPC relation filter](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefAxiomaticCore.lem#L81-L82)
and [Cmm composition](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L1756-L1757)
both need inferred dictionaries.

```lem
let restrict_relation_set rel s =
  { (x,x') | forall ((x,x') IN rel) | x IN s && x' IN s }

let compose R1 R2 =
    { (w,z) | forall ((w,x) IN R1) ((y,z) IN R2) | (x = y) }
```

The class adapter checks unsigned set images inside functions. With
`Basic_classes.SetType` in scope it also checks an image that is the
whole RHS. A binder may be an unrestricted name or an `IN` or `MEM`
restriction by a name or a pair of names. Implicit images close only
the free names in the element, using the [same lexical scope
rule](lem-sugar.md#reading-the-original-expression) as the sugar checker.
Written names must be distinct across generators. They may shadow outer
locals. Each domain sees the preceding bindings only. The guard and
projection see all the bindings, with the last component at index zero.

[`Restriction.PairImage.proposal_iff`](../../../Silmaril/Logic/Lem/Elaboration/Resolve/Restriction/Thms.lean)
characterizes typed reconstructions after closing implicit names.
`PairImage.input_iff` lets unrestricted names range over any type.
A restricted pair needs a set of pairs for `IN` or a list of pairs
for `MEM`. Likewise, a restricted variable takes its collection's
element type. The guard has type `bool` and the output is a set of
the projected type. The anonymous symbols for the inputs and the
guarded result stay in the inference fragment. The common checker
still checks the original syntax, source grouping, dictionaries and set
semantics. More complex patterns fall outside this proposal.
`PairImage.display_iff` relates set construction to homogeneous
list typing. `PairImage.callback_iff` recovers the two component types
of a single pair argument in a nested function.

A set comprehension [requires](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1439-L1449)
`Basic_classes.SetType` on the **projected element**.
`Context.imageResult_needs` identifies this goal when the class is registered.
The usual instance search decomposes a pair goal using the preceding
[pair instance](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L350-L352).
A standalone mathematical fragment without this class gets the plain
result constraint. It does not represent the full library environment.

Lem collects [residual requirements](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1892-L1899)
in a set [ordered by class path and then type](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L272-L281).
First use in an expression can give a different order. Unsigned ordinary
definitions with multiple requirements including `Basic_classes.SetType`
use the same [order](../../../Silmaril/Logic/Lem/Classes/Adapter/Ordering.lean)
as image proposals. Within a class the Lean comparator uses inferred
parameter indices. `Admitted.perm` preserves principality and minimality.
The adapter retranslates the body under the reordered bindings, looking
up each full class and parameter. Signed declarations retain their
written order. Other ordinary definitions retain first-use order.
For example, [Cmm.strict_total_order_over](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L130-L132)
takes Eq then SetType. Its [signed callee](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L582)
takes SetType then Eq. The [body check](../../../Silmaril/Logic/Lem/Standard/Cmm/Defs.lean)
accounts for both positions. See the [intact PPC trial](lem-sugar.md#ppc-utils)
for the comparison with emitted argument lists.

Flat and structured function parameters use the same image constraints.
For example, in `let seconds (_,r) = { y | forall ((x,y) IN r) | true }`,
the wildcard, `x` and `y` have independent types. Only the type of `y`
requires `SetType`. The [regression](../../../Silmaril/Logic/Lem/Classes/Adapter/RestrictionTests.lean)
checks this scheme on both targets without an explicit class method in the body.

Both membership tests and the projected pair in the filter require the same
`Basic_classes.SetType` parameter. Its only method is inactive in
both selections, leaving a Boolean dictionary slot. For arbitrary
pointed carriers, relations, sets and slot values, the
[kernel fixture](../../../tests/lem/examples/PairImage.lean)
proves membership exactly when the relation holds and both endpoints
belong to the set. `targets` transfers this result to the two induced
readings of each saved body.
For composition `('a * 'b), ('b * 'c) ↦ ('a * 'c)`,
`compose_inferred` checks the saved body and the inferred constraints
`Eq 'b`, `SetType 'a` and `SetType 'c`. The kernel tests use original
declarations in reduced files. They do not certify a complete Cmm link
or the semantics of its other declarations.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests \
  +Silmaril.Logic.Lem.Elaboration.Resolve.Restriction.Thms \
  +Silmaril.Logic.Lem.Pattern.Partial.Image +Silmaril.Logic.Lem.Shallow.Targets
lake env lean -DautoImplicit=false -DwarningAsError=true tests/lem/examples/PairImage.lean
python3 -B tests/lem/signatures.py --images --native
```

The [replay](../../../tests/lem/signatures.py) compares the fixture
lines and inferred schemes with the pin, accounting for type variable
renaming. The compiler typechecks complete Cmm on both targets.
Isabelle emission fails on an unrestricted comprehension at line 142.
The larger Lean trial uses complete AxiomaticCore, 28 library inputs
and the [signature fallback](lem-elaboration.md#opting-in-to-a-signature-block)
on MachineDefTypes. **MachineDefUtils and MachineDefValue are slices.**
The trial checks the exported filter type and all eleven named bodies.
It continues from that same link with three clients importing
`Pervasives_extra`. The original two lines of `compose` give a
public body taking the three dictionaries. Both implementations
reject a cyclic endpoint type and a projection that mixes a flat
triple with a right-nested pair. This trial is outside the intact
example checkpoint.

### Polymorphic claims

The pinned [claim checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2613-L2631)
requires a Boolean body and checks assertions for free variables. A lemma
can quantify a type which occurs only in a comparison, as in
[`concat [] = []`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L372).
The common checker keeps those claims as open obligations.

`Rules.claimScheme` receives the component history and frame at the
claim site. The Classes adapter uses the canonical method slot or
qualified value. In the presence of a specification it checks the
entire qualification, including class identities and parameter positions.
Empty dictionaries can have the same Core type. `Frozen` and
`claimScheme_admissible` require the installed signature and an ordered
table of actual factory symbols in that frame. Failure to load the
table or resolve any premise refuses the proposal.

Only leaves of the selected trees become private binders. In
[`relToSet_inv`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L49),
equality on a set of pairs selects `SetType` for each component.
[`lookup_empty`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L132)
needs `MapKeyType` on the key and `Eq` on the optional value's payload.

- `ClaimLeaves.unique` fixes the ordered prefix given the table, scheme
  and substitution. `ClaimLeaves.realized` builds a selected typed
  dictionary at every position in any collision-free input context
  containing these slots.
- `Comparison` records the resolved Boolean matrix and a typing with
  all parameters visible in the universal domains or the common
  operand type. `comparison_operands` recovers both operand typings.
  The composed policy rechecks the source before any term is installed.
- `checked_inputs` guarantees each private binder occurs free in the
  checked term. A method can still ignore a dictionary it receives.
  `Obligation` retains the original scope under subsequent installations.

In [Relation.rel_comp_3](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L160-L168)
two comparisons share the binder `r`. If `r` relates α to β, the
first result relates α to γ and the second relates δ to β. Solving
the whole Boolean matrix at once keeps γ and δ independent.
`Elaboration.inferComparisons` records the resolved signature view,
a typing and a `ComparisonTree`. Each leaf has a qualified operator
and two operands of the same type. Surrounding operators are
monomorphic and take Boolean arguments.

- `comparisons_iff` characterizes typing of the tree by independent
  typings of its operands in the same context. `comparisons_determine`
  says that substitutions agreeing on the binder domains and every
  comparison carrier agree on all generalized arguments.
- `ComparisonTree.sites` retains the operator keys and types in order.
  `comparisonsHook` matches the original scope, position and resolved
  operator. The composed checker elaborates the original applications,
  including the connective. It can still refuse them.
- In [Relation.rel_apply_empty](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L281-L290)
  the comparison with `{}` exposes the result element type. The source
  binder only determines the input element type. `comparisonSet_iff`
  and `setHint_iff` account for the visible nominal set constructor,
  each element and its dictionary requirements in order.

These rules admit an unrestricted leading universal. They decline
uncertain product grouping, hidden arguments and exhausted instance
search. Assertions cannot use them to generalize. Solving the
constraints gives neither the truth of an obligation nor a class law.
Run `lake build --wfail +Silmaril.Logic.Lem.Classes.Adapter.ClaimTests`
for the source regressions. The relation fixture checks both argument
vectors in Core and evaluates a deliberately different connective.

Two more forms arise in the pinned library.

- [`List.splitAt_append` and `splitAt_length`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L654-L661)
  destructure one result with a local pair pattern. For two distinct,
  unannotated variable names, `Elaboration.matrixHint` relates both
  locals to the same product. `pairLetHint_iff` characterizes every
  successful typing and sequence of dictionary proposals by a typing
  of the right-hand side and of the body under two monomorphic locals.
  It requires unambiguous product grouping. Both claims retain one
  payload parameter. Only the append claim needs `Eq` on it.
- [`Map.member_empty`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L214-L226)
  quantifies a key. The map's value type is also free. When a
  predicate consumes a qualified global, `inspected_argument`
  recovers the typed predicate, the exact key and carrier of its
  operand, and the surrounding unary Boolean operators.
  `predicate_determines` proves that substitutions agreeing on
  the leading domains and this carrier are identical. The checker
  supplies the hint only at the matching span and canonical key,
  with the same parameters and no local shadow. A conflicting
  expected type is an error. The map has two parameters. All
  three class premises apply to the key.

The pair pattern stays in the source. The common checker also retains
nested quantifiers in [`index_list_eq`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L489).
The comparisons on lists and optional values need the same payload
dictionary. Claims in which quantifiers remain over arbitrary types
require the full predicate model.

### A quantified element of an outer list

[Sorting.isPermutation_5](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/sorting.lem#L57)
compares two expressions of the form `elem x l`. Both lists have the
same payload type. The original `List.elem` specification puts that
type at the first argument even after the definition has replaced the
specification as the latest source entry. The sugar component consults
`World.claimSignatures` when the ordinary resolver declines a name.
Within one hint pass it remembers successful lookups by canonical key.
It checks for a shadowing local first and instantiates the scheme
afresh at each use, including an imported or ASCII spelling.

`quantifierInputs_iff` characterizes an unrestricted binder in the
claim inference view. Its name must be distinct from constructors.
The remainder has Boolean type under one additional local and has
exactly the same ordered dictionary inputs. The actual quantifier
stays in the source for the sugar checker, which requires full
predicates for unrestricted domains. The inference marker supplies
no quantifier operation.

### Target-specific methods

Lem [intersects the selected targets with each method’s targets](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2527-L2572)
when checking a body. The instance must [supply each original method exactly once](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3414-L3452).
Both the [record type and the factory](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L330-L408)
omit fields unavailable on the target.

In [classes3.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes3.lem)
the four source fields have identical types. On HOL4 the dictionary
retains positions 0 and 1, on Isabelle positions 0 and 2. In each
case the second retained method occupies dictionary slot 1. The
instance supplies the last two bodies in reverse declaration order.

- `targetClass_fields` derives the ordered names and types of the
  retained fields from `Source.ClassIn`. The inventory keeps the
  complete class and records a proper subset under that descriptor.
  Specifications, method selectors and factories use the same layout.
- `restrictInstance_field` identifies the source body and specialized
  type at each retained slot. `FactoryFields.profile` preserves the
  head, prerequisite order, parameter names and default flag.
  `Mixed.realizes` gives the value of each installed field after any
  checked extension.
- `otherFields_iff` characterizes the exact complement.
  `Hidden.checked` recovers a private typing with dictionary insertion
  or a separately lowered child from the enclosing policy for each
  such field. `InactiveField.denotes` gives a unique meaning for each
  interpretation of the private symbols when the backend uses the
  enabled Core data operations.

A selected field can use only executable names. A hidden field can
refer to a type-only import in the private checking fragment. An
expression requiring both a private symbol and syntax supported only
by another adapter can still fail. The linker checks availability of
the imported signature separately. The class adapter cannot mark an
ordinary pending signature as unavailable.

[TargetTests](../../../Silmaril/Logic/Lem/Classes/Adapter/TargetTests.lean)
uses explicit empty representations for the type-only names. It
checks both selections through an imported constrained function,
rejects missing, repeated, mistyped and inaccessible methods, and
exercises a conditional default with an ASCII alias.

The [literal example](../../../Silmaril/Logic/Lem/Classes/Adapter/TargetValues/Defs.lean)
links the original class file, including the Coq printer and HOL-only
definition, with a small `Num`, an include in `Pervasives_extra` and
a client. The file's SHA-256 is
`4d07dc698fa8d53329a3830c7f62d4f018866b448fa4ded2373bf588647ce34c`.
The [kernel proofs](../../../Silmaril/Logic/Lem/Classes/Adapter/TargetValues/Thms.lean)
identify both layouts, the client's qualified and lowered schemes,
and the excluded symbols. For **every** Boolean argument,
`TargetValues.common_value` gives 0 and `TargetValues.own_value`
gives 2 on HOL4 and 1 on Isabelle. They use the imported scalar
equation in the final world and the numeral payload in the
preceding world of each body. These are equations for the linked
Core interpretation with the reduced imports. The
[whole-file checkpoint](lem.md#results-with-applicable-supplies)
uses a separate set of explicit interpretations for the full library.

### Classes without methods on the target

The [SetType](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L263-L269)
and [MapKeyType](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L44-L50)
comparators are only available to OCaml and Coq. On HOL and Isabelle
the adapter keeps each class identity, instance head and prerequisite.
`active_empty` and `erased_iff` characterize exactly which class
notes produce an empty dictionary. `Source.InstanceUsing` checks the
complete list of named bodies against the original declaration. Its
second lookup determines the types of the prerequisite dictionaries.

[Inactive.lean](../../../Silmaril/Logic/Lem/Classes/Adapter/Inactive.lean)
checks the original fields in a private signature. Forwarding a hidden
method still requires the corresponding class. `InactiveFields.denotes`
gives a unique source value for each interpretation of the private
symbols, type assignment and set of prerequisite values, provided
Core data is enabled. Alternatively, `Mixed.realizes` recovers each
original field as a premise of the composed checker.

The only term installed in either case abstracts the prerequisites
and returns the Boolean tail of the empty dictionary. `installed_empty`
proves that equation in every later world. No private name, field
projection or interpretation of an unavailable comparison is exported.
`checkInactive` accepts a read-only lookup of unavailable schemes.
The file adapter supplies `s.visible.unavailable`. Compose
`Elaboration.Unavailable.adapter` before Directives to check and
lock the selected empty representation. The
[pinned default](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L267-L269)
can then use `defaultCompare` at its original scheme in that private
scope. `Context.unavailable_symbol` identifies the private symbol by
canonical key when the specification is plain and there is no private
class note. No runtime symbol implements the unavailable comparison.

### Constraints of type-only imports

The [pinned Set extrema](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L571-L591)
require `SetType 'a` and `Eq 'a`. Even a Coq-only method forwarding to
`findMin` needs both on HOL4 and Isabelle. Lem
[checks instance prerequisites](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2563-L2574)
after intersecting the method's target set with the selected targets.

To support an unused foreign operation with a class prefix, a policy
must check the original classes in the declaring scope, publish the
type-only specification, and record `.typeOnly key projected` with
the existing Classes component. In the
[Collections installer](../../../Silmaril/Logic/Lem/Library/Collections/Unavailable/Extrema.lean),
`Recorded.spec` requires the exact `Origin` in the preceding
inventory and a vacant key. `typeOnly_note` recovers the projected
scheme and proves both lookup channels unchanged.

`Context.checkView` takes the original namespace as well as the
unavailable lookup. After resolving the spelling, `constraintCount?`
finds the original `val` by canonical key, looking past directives and
through modules. The count distinguishes a plain specification from
one that needs a typed note. The declaring policy certifies the class
identities, positions and order in that note. The checker never
resolves the class names again in the caller's scope. A missing
specification, missing required note or incompatible scheme fails.

The [private checking laws](../../../Silmaril/Logic/Lem/Classes/Adapter/Private/Thms.lean)
characterize this lookup. `InactiveField.forward` inverts a typing of
a method whose body is an identifier resolving to a type-only key
with no callable or private method entry. It recovers one substitution
for the result and every requirement, and selected evidence whose
residual constraints belong to the instance prefix.
`Inserts.parameter` and `InactiveField.parameters` show that a
specialized bare-parameter requirement must occur in the prefix, even
under lambdas and applications. These results need neither a private
interpretation nor a search termination hypothesis.

[Tests](../../../Silmaril/Logic/Lem/Classes/Adapter/Private/Tests.lean)
exercise both targets with direct references, a re-export and an ASCII
alias. They reject each missing prerequisite, an incompatible result,
and a class with the same spelling in the client's scope. Pinned Lem
can emit an active call using the foreign printer. Standard rejects
active calls unless the profile supplies a runtime interpretation.

### Arguments of instance methods

The [pinned checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2559-L2578)
requires [variable arguments](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/pattern_syntax.ml#L66-L74)
for inlining instance methods. For example, `let c _x = true` and
`let c = fun _ -> true` are legal. `let c _ = true` is rejected.
To destructure a pair, write `let c = fun (x,y) -> ...`.
Parentheses and type annotations can wrap a variable. Names must
be distinct and cannot denote visible constructors.

`Source.methodsIn` checks the original declaration **before**
currying its body or omitting a field at a target. It uses the
directive reader's variable recognizer. The
[source laws](../../../Silmaril/Logic/Lem/Classes/Source/Thms.lean)
characterize accepted formal lists by the independent `Argument`
rules. `InstanceUsing.arguments` recovers a distinct list of
such variables for every function binding of a checked instance.
The body checker still sees every annotation and every lambda
pattern written in the expression.

### Numeric literals

The [typechecker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L910-L920)
adds a `Num.Numeral` constraint. The
[transformation](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L735-L749)
can apply `Num.fromNumeral` to the raw payload. The class hook checks
the canonical [inline class](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L33-L35),
its visible declaration, its installed selector and the ordered
instance evidence. Local shadowing of the spelling `fromNumeral`
cannot redirect this lookup.

For a combined policy use `(Classes.Adapter.numerals cls scalar hd).orElse hooks`.
Both components project into the same policy at carrier model `D`.
The equality `hd : D = Library.Scalar.types base` identifies the
scalar payload model. For a prepared carrier table with
`h : Library.Scalar.Realizes D`, use `base := D` and `h.eq_types.symm`.
See [the integration tests](../../../Silmaril/Logic/Lem/Classes/Adapter/Integration.lean)
for an executable example. This hook uses the ordinary class policy
and introduces no primitive or type family.

Application constraints can propagate the expected result or another
operand's type to a numeric literal. The shared checker then checks
both original operands. No default type is guessed. Structured
targets can use declared dictionaries to discharge prerequisites.
A residual `Numeral 'a` is an error. `Converted.denotes` gives the
selected evidence and proves that the emitted term applies its
interpreted field to the exact parsed natural number, for every type
assignment and local environment in the enabled scalar model.
Numeric patterns, length arithmetic and backend-specific literal
printing are outside this rule.

### Independent result parameters

In [Machine_word.extract_concat_test](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1491-L1496),
the two input widths of `word_concat` leave the output width undetermined.
The other operand of equality fixes the outer result at `ty16`. An
annotation fixes the inner result at `ty11`. For an ordinary curried
application with an open result, `Adapter.mixedArrow` tries the expected
result before checking the partial application. It requires a rigid
arrow and unambiguous tuple grouping. An ordinary application containing
a pattern lambda can use the same solve even without an expected result
when the function type in the constraints contains metavariables.
A rigid head keeps its original type. This avoids a cast between
different representations of a nominal type's argument vector during
kernel reduction.
In [List.lookupBy](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L860-L863),
the final list determines the pair type in the predicate of `find` and
the domain of the projection passed to `Maybe.map`. The pattern lambda
contributes a fresh variable. The pattern adapter checks it and its
body once the arrow is known. `Adapter.LookupTests` checks both targets,
first-match selection, a miss and invalid binders and results.
It also checks the [three lookup assertions](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L869-L871)
and a deliberately false claim. The mixed operand reader visits each
written tuple component with fresh variables and forms a right-associated
product for the solve. This lets one annotated value constrain a whole
list of pairs. The original grouping checks still apply.

`Hints.solveArrow_types` proves that the joint constraints admit a
solution and that every solution gives the same function, argument and
result types whenever the solver returns an arrow. Unhandled syntax
may contribute only a fresh variable. `mixedApp_children` recovers
independent source typings under the composed rules, agreement on
domain grouping and the exact Core application of the two terms.
[OperandTests](../../../Silmaril/Logic/Lem/Classes/Adapter/OperandTests.lean)
checks the original assertion syntax and both directions of propagation
with a nominal family of Boolean cells. Word operations and length
arithmetic belong to the word model.

### Enumerated sets

When the visible `set` constructor is `Sugar.Sets.head`, the mixed
application rule shares one fresh element type across all members,
including a later annotation. This connects a predicate to its input
and to both operands of the comparison in
[Set.filter_1 and filter_2](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L354-L355).
The class checker rechecks the original applications and literals.

For the following polymorphic `filter_emp` lemma, the same nominal
type in `Elaboration.matrixHint` links an empty set to the domain of
the predicate. `setHint_iff` proves that a proposal at `set α` has
exactly the typings of all its members at `α`, with the concatenated
member premises in source order. This includes empty sets. The
anonymous symbols only constrain types. Sugar supplies the set
interpretation, checks the members and requires any needed equality
or quantification operations. The hints introduce no set axioms.

## Examples

`Examples.runEq` accepts the parsed [Eq class](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L22),
[Boolean instance](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L275)
and [listEqual and list instance](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L97-L105).
It infers the element constraint from `listEqualBy (=)`, installs the two
factories and evaluates both `(=)` and `(<>)` on Boolean lists. Only
`equiv`, `not` and `listEqualBy` are supplied as shallow primitives.

`Examples.runCompare` reads the original
[`SetType` class and Boolean instance](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L263-L289)
and [`MapKeyType` class and conditional default](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L44-L50).
The designated runtime realizes the nominal `Basic_classes.ordering`
as Lean `Ordering` and supplies `boolCompare`. The factory forwards
`mapKeyCompare` to `setElemCompare`.

The [evaluation tests](../../../Silmaril/Logic/Lem/Classes/Tests.lean) also
exercise a conditional default modeled on the forwarding of
[`MapKeyType` to `SetType`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L44-L50).
They deliberately use two implementations that disagree. The previously
compiled method keeps its value when transported to the extended world.
Translating the original method reference again there selects the newer
default, just like a fresh lookup. The
[search tests](../../../Silmaril/Logic/Lem/Classes/Resolution/Tests.lean)
cover defaults, nested prerequisites, fallback, cycles and override warnings.

### When to insert dictionaries

The reference [OCaml lowering pass](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L772-L810)
performs instance lookup again, including for
[constrained constants](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L877-L917).
For a concrete method use on each side of a later conditional default,
the pinned OCaml output can use the default at **both** sites.
Ending the file before the default can change the earlier result.

The same distinction applies across files on HOL4 and Isabelle.
In `History.Tests`, placing `Later` after `Direct` leaves the installed
HOL4 value true. The reference printer emits false using the final
instance. Rechecking the earlier `Use.Reader.seen` against the final
table also gives false. A direct call can inline the selected field,
whereas printing a constrained call can fail to name an unimported
dictionary after typechecking succeeds. Standard can evaluate it
using the typed factory. These checks establish neither printability
nor equivalence to final-table translation of the whole program.

A target-selected inline binding of an existing local method or qualified
function installs a private, separately checked body at the original
qualified scheme. Put the class hook before the generic replacement hook.
Both source spellings resolve through the same canonical key. A second
replacement on the same target is rejected. In tests with deliberately
conflicting instance and inline bodies, pinned Lem emits the following
choices for HOL, Isabelle and OCaml.

| Use | Choice |
| --- | --- |
| Method at a concrete type | Project the selected instance |
| Method at a bare parameter with an inline replacement | Call the replacement |
| Constrained function with an inline replacement | Call the replacement |

The adapter implements these choices, including the parameter test in
`Symbol.meaning`. Checking still requires the original dictionaries.
A new choice affects later jobs. In the pinned compiler it can also
affect earlier jobs. In particular, a replacement of a constrained
function changed the earlier call in the emitted OCaml program from
false to true when comparing the prefix with the full file.

For an earlier value job `Job.install s d p`, call
`Classes.Adapter.retranslate w info s d` with the later world and
inventory at the desired cutoff. This checks the original syntax
at its original qualified scheme, using the job's lexical namespace for
names and the supplied inventory for dictionary and replacement choices.
The result contains a `Retranslated` certificate and satisfies
`Defines.denotes`. It leaves installed symbols intact. Retranslation is
local to this body. Transitive dependencies and instance factories
already compiled in the world keep their original implementations.

The caller chooses the table at translation time. To defer insertion,
retain the typed expression over `source F`. Across a signature extension
`f`, use `t.map (Symbol.map f)` and call `Backend.close` with the desired
table and prefix. The new prerequisites must still be checked. Mapping a
previously closed term by `f` preserves the factory references already
chosen. For a fixed resolved term, `Translates.agree` proves equal evaluation
of two translations in a model interpreting Core data, provided the later
table retains the earlier selected trees at each specialized use site.
This condition concerns just the goals occurring in the term. It excludes
a change of resolved function or a conflicting choice at such a site.

### Transport through typed imports

Use `Evidence.map f` to rename factory symbols through a Core
signature morphism. `Derivable.map_iff` and `Selected.map` show that
ordered search preserves its choice, including the reasons for skipping
earlier candidates. The morphism need not be injective. In a model of
the larger signature, `Evidence.interpret_map` gives the same value
as in the reduct.

For a changed table, `Backend.reinsert` guarantees that running
dictionary insertion again on the transported source body succeeds
if the table retains the choices at its use sites and search decides
those uses. `Translates.agree_map` proves equality of evaluation when
both interpretations realize Core data.

`Classes.Adapter.reinsert_after` specializes these results to the
linker. The earlier and later tables must represent the same ordered
canonical factory keys and profiles. Any checked extension of an
enabled world preserves their interpretations. Given an earlier
translation, the later world's data operations and a sufficient search
budget, **a later translation exists** and agrees on every type and
local environment. A changed source symbol, such as an inline
replacement, is outside this guarantee. For a changed table see
[re-selection at scoped calls](#re-selection-at-the-original-scoped-calls) and
[agreement of observations](lem-instance-coherence.md).

## Source trees for constrained applications

[Classes.Reconstruction](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Defs.lean)
provides a form for a qualified value or method in the
[common syntax judgment](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean).
The leaf retains the original path, lexical non-capture, canonical
resolution, exposed symbol, ordered instance table, type substitution
and one selected evidence tree per constraint. Each abstract leaf
must have a correctly typed local slot. The source reading interprets
these trees and invokes the symbol on their values. Ordinary application,
lambda and infix nodes preserve the operands, which may use other
adapters.

`licensed` uses the history of the included class component at the
original namespace. `realizes` requires the designated data primitives
and works at every assignment of the type parameters and locals.
`Arguments.meaning_push` and `meaning_rename` describe transport of
abstract evidence under local binders. For an extension of the
signature, `licensed_map` keeps the original choice. `realizes_map`
interprets it in the reduct of the later model. These laws require no
agreement between different instance tables.

The [proposer](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Read.lean)
uses the supplied Core type to specialize the plain source scheme.
It requires the exact head term, including dictionary order and factory
identity. It declines isolated heads with ambiguous source tuple
grouping, undetermined arguments, missing local slots or inconclusive
instance search. `openArgs?` removes precisely the dictionary lambdas
of a stored definition and returns a proof that abstracting the
remaining body reproduces the whole term.

The [two-file example](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Examples.lean)
reconstructs a polymorphic body and an imported call on both prover
targets. The methods have the same Core type. Reversing their local slots
fails reconstruction. `Examples.interprets` relates the saved definition
to the original expression at arbitrary dictionary values in any model
with the designated data and list primitives.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Examples
```

### Calls that need the source grouping

[Indexed.proposer](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Indexed/Read.lean)
can be combined with the isolated-head proposer using `Read.Proposer.sum`.
It splits off exactly the written operands of an application. Each one
becomes a separate child in the common reader. The remaining Core head
supplies the type at which to check the declared or inferred scheme.
`Adapter.Domains` requires a source key for every operand.
`Shape.Specialization` requires a single solution for the parameters
in the language of keys. The reader checks the entire lowered head
against the saved term, including the identities of nested factories.

[Call.evidence_unique](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Indexed/Thms.lean)
proves that any solution of those same equations and selection in the
same table gives exactly the same evidence tree. `Call.rule` establishes
the class adapter's application judgment. `licensed` supplies the
corresponding step of the composed policy. The model law applies at
every type assignment and local environment with the designated data
operations. In a larger world, `mappedReady` requires each child to be
the image of an original premise. `mappedReady_map` establishes this
for transported children. `realizes_map` interprets the retained
factories in the reduct.

The standalone `Indexed.proposer` supplies no extra keys for ambiguous locals. It declines a
prefix if an unconsumed domain could have more than one grouping.
This prevents the ordinary application rule from using a successful
prefix to bypass a conflicting later operand. A bare higher-order
reference that needs its receiver's type key is outside this form.

In the [imported example](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Indexed/Examples.lean)
the two operands of both saved calls are identical Core terms. The
same conditional default applies to both. Its prerequisite selects
a different instance for the flat triple and for the pair containing
a pair. On both targets the kernel checks the original jobs, the
distinct answers and rejection of swapped terms and mixed operands.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Examples
```

### Reading a saved definition with scoped keys

Use [`Classes.Grouping.Scoped.public?`](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Standard.lean)
with a Standard link, public path, requested signature and depth bound.
It can read a class call on a local tuple even when the Core type does
not determine the immediate tuple width. It checks an **existing**
`Job.definition` translation. For class-managed `Job.install` sites,
use [`Scoped.installed?`](#propagating-a-receiver-domain-into-a-callback).

The [term reader](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Read.lean)
finds the original job in its lexical namespace and reads the exact
saved body. In a let, it proposes a key for the initializer in the
incoming scope and pushes that key for the body. In a lambda, the
binder annotation or the enclosing arrow can supply the domain.
Unknown slots hide older bindings of the same name. The indexed
reader checks the source operands in this scope and compares the
selected head, including its hidden arguments, with the saved head.
It still refuses an ambiguous unconsumed domain.

The [second pass](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Check.lean)
returns a proof of `Tracks` for the **same tree**. It checks
specialization at the recorded global arguments, annotations, both
branches, each let initializer and each ordered extension child.
The outer key comes from the installed or declared scheme, with
recovery only for a uniquely grouped scheme. A custom `Hint`
may supply intermediate keys. A `Plan` supplies child scopes and
keys satisfying the local rule of an extension. Neither replaces
the recursive checks. `At.sum` and `Plan.sum` combine profiles.
`indexedPlan` also checks trees from the original indexed reader.

* [`Scoped.tracked_call`](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Thms.lean)
  identifies the saved call's local environment and result key.
  `Scoped.application` derives `KeyedApplication` with
  `Shape.Typed` for every operand of the actual dictionary head,
  including in a combined profile. This uses the same table,
  specialization and evidence as `Indexed.Call.evidence_unique`.
* `Certificate.typed` gives extrinsic shape typing on the original
  RHS. `Certificate.lowers` gives the lowering of that RHS to the
  saved term. `Certificate.denotes` identifies the public value
  with the source tree's interpretation in the linked runtime at
  every type assignment. For other models, `Scoped.realizes`
  requires the designated data operations. The expression evaluation
  theorem also requires the designated lists.

The [two-file test](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Tests.lean)
uses imported aliases, an inferred polymorphic identity and two
inferred tuple values. The kernel checks two uses of a local on a
flat triple, then a shadowing let and a method call inside the
conditional operand on a nested pair. On both targets it identifies
the selected factory and **both** operand keys, proves the opposite
Boolean answers and checks the signed function domain. It proves
that the original empty-scope reader declines both let calls. A
forged key for the unused outer initializer survives the term check
but fails the shape check.

Success is decidable for these bounded proposals. Failure can mean
missing keys, insufficient depth, an unsupported form, or a changed
instance table whose new choice differs from the saved term. This
profile covers ordinary expressions and indexed calls. Other forms
need their own rules. No completeness of inference or equivalence
to unrestricted upstream elaboration follows.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Grouping.Scoped.Tests
```

### Propagating a receiver domain into a callback

Consider two functions taking a callback, one at
`(bool * bool * bool) -> bool`, the other at
`(bool * (bool * bool)) -> bool`. The callback
`(fun x -> tag x x)` needs the grouping of `x` to select the
instance. The erased carrier of the receiver leaves this open.

* During linking, [`Adapter.callbackApp`](../../../Silmaril/Logic/Lem/Classes/Adapter/Receiver.lean)
  handles a bare lambda on an ordinary monomorphic named receiver
  when the first callback parameter has an ambiguous carrier.
  The existing mixed-application constraints must give the same
  Core arrow. `receiving` reads the scoped arrow and preserves any
  independently available operand key. Only if that key is absent
  does it try checking the operand at the receiver's domain.
  `Receiving.agrees` derives the mixed application's original
  `DomainAgrees` requirement. Both children are then checked
  through the active policy with their keys. A failed check
  commits to the diagnostic.
* During readback, the receiver supplies a tentative domain at the
  operand site. [`Tracks.rigid_app_iff`](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Thms.lean)
  explains why this works. For **any** fixed rigid receiver tracked
  at a grouped arrow, tracking the application is equivalent to
  checking the argument at that domain and returning that result key.
  `Tracks.lambda_iff` then requires agreement with the written
  parameter and checks the body in the extended scope. These laws
  allow arbitrary extension rules. They do not rely on which instance
  has priority.
* Use [`Scoped.installed?`](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Installed.lean)
  for a `Job.install` with indexed calls under such binders. It uses
  [`Linked.source?`](#reading-an-exported-definition), the original
  job's key, and its ordered dictionary slots **before** any later
  instances. `Installed.typed` and `Installed.lowers` concern the
  original RHS in that frame. `source.saved` identifies the transported
  term at the export. `Installed.denotes` gives the public value
  at every type and dictionary assignment using the original
  runtime. The profile supports ordinary nodes and indexed calls.
  A missing root key or unsupported child can still prevent readback.

The [continuation test](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/ReceiverTests.lean)
imports the previous two files. On both Standard targets, the two
receivers are equal functions at the erased carrier, with distinct
source domains. The same bare lambda in the two calls selects
different factories and returns opposite answers. The kernel also
checks the diagnostics for five independent continuations that
disagree with the receiver or the second operand. At the
[pinned revision](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
the compiler accepts the calls and rejects these five conflicts.
The generated HOL4 and Isabelle definitions agree on the receiver
equality and the distinct Boolean results. This comparison is
specific to these inputs.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Grouping.Scoped.ReceiverTests
```

### Re-selection at the original scoped calls

To check whether later registrations preserve the dictionaries of a linked
definition, pass the result of `Scoped.installed?` to
[`Scoped.Reselection.check?`](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Reselection/Check.lean).
It traverses the original source tree, including operands and binders.
Each call supplies its own canonical symbol, grouping keys, ordered
constraints and evidence from the preceding table. `fresh?` reruns
indexed search in the final table and checks the required local slots.

* `some (.isTrue h)` proves `Preserved`. Every encountered indexed call
  retains every factory in the original order, including prerequisites.
* `some (.isFalse h)` refutes `Preserved`. The check requires successful
  re-selection and verifies that the symbol comparator recognizes the
  original tree against itself before using a mismatch as evidence.
* `none` is inconclusive. Examples include exhausted search, an unavailable
  local dictionary and an opaque original symbol. `verdict` reflects a
  successful Boolean observation into a proposition.

[Signature transport](../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Indexed.lean)
alone preserves indexed choice (`Grouping.Choice.map`). Given the two
installed tables and their groupings, `Scheduled.Site.grouped_iff` proves
that the transported evidence remains selected exactly when no node has
a distinct viable predecessor in the final indexed table. At a fixed
source goal, restoring the factory tree to Core reflects its identity.
[`Reselection.retained_iff`](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Reselection/Thms.lean)
gets the old indexed witnesses from the checked call. Viability can
change even among the earlier candidates.

`Retained.supplies` identifies each unique final dictionary value in any
model with the earlier choice at the reduct. `Preserved.denotes_iff`
gives existence and uniqueness of the reinterpreted source value at
every type and dictionary assignment. It equals the installed public
value. `Preserved.admitted_iff` extends this to admitted linked models
realizing the original data and list constructors. The
[source judgment](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Reselection/Defs.lean)
requires final-table supplies at every encountered call. Other symbols
keep their interpretations. This result covers the scoped reader's
ordinary nodes and indexed calls in one fixed schedule. It does not
recompile dependencies, change lexical name resolution or guarantee
that the backend can print every newly selected dictionary.

In the [three-file regression](../../../Silmaril/Logic/Lem/Classes/Grouping/Scoped/Reselection/Tests.lean),
Client imports Base. The later Provider's names stay hidden. Its
registrations still participate in [ordered lookup](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1016-L1094).

| Client | Effect of adding Provider |
| --- | --- |
| `three` | The flat triple keeps its factory and returns true. |
| `two` | Same lowered carrier, different source key. The pair factory stays. Its prerequisite switches from ordinary `Flag bool` to an earlier default requiring the newly available `Gate bool`. The result changes from true to false. Depth two is inconclusive. |
| `same` | An ordinary `Echo bool` overrides the previous one. Both calls return true. The [coherence check](lem-instance-coherence.md) establishes agreement of the declaration despite distinct suppliers. |
| `ask` | The bare parameter keeps the caller's dictionary, even at depth zero. |

Run the exact input strings with `lem -hol -isa -no_dep_reorder -wl_inst_over warn base.lem client.lem`,
then append `provider.lem`. The pinned compiler emits the results above
and [reports the ordinary overlap](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3354-L3364)
only for `Echo`. This [warning is disabled by default](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/reporting.ml#L254).
Its absence gives no assurance about `Flag`.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Tests'
```

### Reading an exported definition

[Linked.definition?](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Linked/Read.lean)
takes a `CrossTarget.Spine`, the public path, the plain
`Elaboration.Signature`, the ordered class requirements and a depth
limit. Use `CrossTarget.Spine.standard` on a Standard development.
This reader handles `Job.install` for class-managed definitions,
including inferred definitions with no residual requirements.
Use [Read.definition?](lem-expression-reader.md) for a `Job.definition`.

The [source certificate](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Linked/Defs.lean)
uses the existing scheduled origin and original body check. It
compares the complete qualification and parameter names. The
common expression reader runs in the preceding frame with the
original factory order. `Source.saved` proves exact term identity
at the exported key after transport. A later override need not
make the same choice. This is the installed definition, which can
differ from Lem's whole-program retranslation.

`source?` and `Source.read?` expose the two stages. A client can
combine `Source.proposer` with additional rules for the same
preceding frame. `Definition.eval` and `Definition.admitted`
require the standard data and list operations and the interpretation
law of those rules. For the class profile, `Certificate.denotes`,
`hol4` and `isabelle` equate the exported and translated values to
the source reading for every type and dictionary assignment.
`Certificate.admitted` needs the two primitive laws in the original
frame's reduct. These are internal interpretations of one linked program.

The [regression](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Linked/Examples.lean)
imports an ASCII alias through a module alias. Even after a conflicting
instance, the original definition uses the earlier factory. Reversing
identically typed constraints or renaming the parameter fails.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Examples
```

### Checking a whole installation

[Classes.Reconstruction.Whole](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Defs.lean)
works at the installation itself, including a local inline alternative
with no final public spelling. The contract requires an active binding,
the original lexical specification or a checked inferred interface,
a new note identifying the qualification or alternative, and exactly
one fresh Core definition followed only by notes. The intrinsic RHS
must emit its open body exactly. This check includes the order of all
dictionary arguments, even if their Core types coincide.

The [reader](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Classes.lean)
accepts the actual extension, scope, declaration, publication and
proofs of the preceding policy and carriers. `read?` uses the ordinary,
separate and grouped class rules. `Lexical.read?` uses Standard's
combined rules for the same world, including inline bodies, pattern
views, scalar literals, datatypes and sugar. `readWith?` takes a
fixed profile and proposals for additional forms. Each extended
lambda must expose its sole lexical body. The combined reader
[proves this property](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Binding.lean)
for both `At.forms` and `Guarded.Form`. Failure is inconclusive.
These readers do not cover instance declarations, recursive groups,
numeric families or external values.

For a prepared Standard link, pass
[`Lexical.install p`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Install.lean)
to `Read.Combined.Guarded.reader p`. This preserves the same expression
rules for ordinary definitions and claims. Use `InstallReaderAt.union`
with other installation callbacks at that policy and carrier model.
`install` handles the class rules alone. `installWith` takes the
client's profile and step function.

`contractWith` and `lawWith` compose with the common whole-source
contracts. `Body.installation` supplies the one written operand,
recovered by stripping exactly the binding's implicit wrappers.
`Body.matches` identifies the chosen tree. The single family member is
open in all type parameters, formal variables and dictionaries.
`Body.eval` interprets the operand at every lexical environment.
`Body.admitted` relates the newly installed symbol to the entire RHS
in the preceding reduct, assuming the data, list and form laws.
`Lexical.denotes` discharges these laws at the designated runtime.
`expands` proves unique extension of each admitted input model,
preserving all its primitive assignments. This job has no primitive
batch. These theorems impose no law on a dictionary argument.

The [kernel examples](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Examples.lean)
include a structured formal, a local let, an empty prefix, an inline
alternative through an alias and a rejected dictionary permutation.
The lexical profile also handles the original
[tuple comparisons](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L312-L477).

The [integration tests](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Tests.lean)
match a complete client of a typed import on HOL4 and Isabelle/HOL.
The kernel checks that the new batch has one installation, that all
jobs match and that its assertion evaluates to true. The imported
class and instance declarations are outside this batch. A separate
executable check retains both type parameters of a structured formal
whose method call selects between string literals.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Tests
```

### Pending constrained signatures

A signed definition has a separate installation for its constrained
`val`. [`Specification.install p.classes fuel`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Specification.lean)
checks the preceding class identities, parameter names, ordered
requirements, type, available spellings, optional grouping, entire
publication and a single new specification note. `Reservation.noOperands`
justifies the empty domain for this header. `Posted.recorded` and
`Reservation.frozen` recover the same qualification from the new log.
`Posted.preserves` proves that lookup, families and all interpretations
are unchanged. `Posted.absent` excludes any runtime implementation at
this step. `Reservation.discharged` uses the completed link to find
the later symbol at the advertised lowered scheme. A supplied external
value or an unavailable declaration needs its own contract.

The [kernel regression](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/SpecificationTests.lean)
composes this callback, `Lexical.install` and
[`Declarations.installReader`](lem-class-declarations.md) on both
targets. It matches every job of the nine-declaration example and
rejects a predicate permutation that preserves the entire publication.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Whole.SpecificationTests
```

### Qualified values under a supplemental policy

Use [`Under.install p inc fuel hooks`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Under.lean)
when the prepared policy is a component `inc` of the policy that
linked the file. The header and expression rules read the history
through the same component, `p.classes.trans inc`. The supplied
hooks can suggest children. Every child must still match the
original source and the typed term in the preceding world.
`Under.read?` returns the header and open body at a single site.
`Under.denotes` gives the equation at the designated runtime.

[Primitive inputs](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Models.lean)
can vary across interpretations. Pass
`withSignatures I (Under.install p inc fuel hooks) fuel` to
`Read.Combined.Guarded.readerWith p inc` for an installation
policy `I`. The same callback constructor accepts `Lexical.install`
or the separate class reader. Pending signatures and values have
disjoint domains by their written operand counts. The input laws
are equivalent to matching the chosen trees by `Specification.input_iff`
and [`qualifiedWith_iff`](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean).

* `assignment` gives a unique permitted primitive table for each
  admitted preceding model. Neither kind of job introduces a
  primitive. `runtime_assignment` supplies an input even for a
  policy that rejects every primitive batch.
* `Adds.equation` identifies the stored Core definition in every
  admitted extension, with the older symbols interpreted by reduct.
  `Body.agrees_at` transports the source equations to a site of a
  completed link. They require the preceding data and list laws and
  realization of the selected expression forms. They quantify over
  all type assignments and dictionary arguments.

The [kernel tests](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/ModelTests.lean)
link the original [`pairEqual` signature and body](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L313-L314)
against a small typed import on both targets. They check all client
jobs, the equation for two arbitrary comparisons, both Boolean
outcomes and unique extension of every input model. The later inline
alternative in the library is outside this client.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Whole.ModelTests
```

### Passing a constrained value to a receiver

In [Cmm](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L1084-L1096),
`Leaf consistent_hb` needs the grouping of the input to
`consistent_hb`. A triple and a pair ending in a pair have the
same Core type. The [received operand rule](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Received/Defs.lean)
keeps the bare reference, canonical name, plain scheme and
ordered dictionary trees. The receiver is a child of the original
application and can use any other licensed profile.

[`Received.proposer`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Received/Read.lean)
checks the receiver's grouped source type in the preceding namespace.
It solves the whole operand scheme against that domain, resolves all
requirements and compares the resulting operand with the installed one.
It declines when the grouping depends on an unknown local key.
[`Operand.evidence_unique`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Received/Thms.lean)
determines each factory tree among solutions at this domain and table.
`realizes_map` applies the receiver to the independently interpreted
operand in any model whose reduct realizes Data. `licensed_map`
requires a world extension, the original component history and a
transported receiver child.

For qualified installations use
[`Scoped.install p inc root hooks allow`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Scoped.lean)
with the same filename and pattern permission as
`Pattern.Source.Completion.Scoped.reader`. In Cmm the parameter
permission justifies the refutable list pattern of `consistent_hb`.
A miss returns the result carrier's point. The eight clients pass
the installed function to `Leaf` and need no such grant.
Use `fun _ => none` to withhold all pattern completions.
`Scoped.denotes` gives the installed symbol's runtime equation for
every type assignment and dictionary environment. The preceding
`inputReader`, `Body.agrees_at` and `assignment` laws apply unchanged.

The kernel tests check imported-file isolation, hit and miss with an
arbitrary dictionary, and both ways of exchanging the operands of
two receivers with equal Core types and distinct tuple instances.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Whole.ScopedTests +Silmaril.Logic.Lem.Classes.Reconstruction.Received.Tests
```

### Checking polymorphic equality without evaluating it

The [equality regression](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/EqualityTests.lean)
uses the [Eq header and selected inline](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L21-L77)
with a qualified client on each side of the inline. The predicate
supply is a variable of type `(D : Core.TypeModel) → Standard.Predicates D`.
The kernel checks every job on HOL4 and Isabelle/HOL without reducing
the supplied operation.

The [earlier binding](#when-to-insert-dictionaries) keeps its dictionary
field. The later binding uses structural equality. Its law comes
from [the checked installation](../../../Silmaril/Logic/Lem/Library/Basic/Installation/Thms.lean)
and the supplied full predicate model. For every pointed carrier and
every dictionary, the later comparison returns true exactly for equal
inputs. At `Nat → Bool` this means pointwise equality. No enumeration
of the carrier or executable equality test is required.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Whole.EqualityTests
```

### A method whose result omits its type parameter

In [Machine_word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L15-L47),
`size : nat` does not name the class parameter in its result.
When specialization by the plain type fails,
[`localArgument?`](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Read.lean)
tries the caller's single rigid parameter for a unary symbol. It
requires typed slots for every requested class at that parameter
and checks substitution into the whole plain type. The reference
reader still checks the name, dictionary selection and exact
installed term. Multiple rigid parameters require other evidence.

The [kernel tests](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/SizeTests.lean)
recover `size_itself` and
[`size_test_fn`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1384-L1385)
on both targets. For every dictionary, an earlier use returns the
local field and the two later uses return `native_size` at the
caller's parameter. [Word](lem-words.md#carriers) supplies the
interpretation of that primitive.

## Build

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Classes.Adapter.Private.Thms +Silmaril.Logic.Lem.Classes.Adapter.Private.Tests +Silmaril.Logic.Lem.Classes.Adapter.TargetTests +Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Thms +Silmaril.Logic.Lem.Classes.Adapter.KeyTests +Silmaril.Logic.Lem.Classes.Adapter.Specialization +Silmaril.Logic.Lem.Classes.Adapter.Tests +Silmaril.Logic.Lem.Classes.Adapter.Integration +Silmaril.Logic.Lem.Classes.Link.Thms +Silmaril.Logic.Lem.Classes.Tests +Silmaril.Logic.Lem.Classes.Resolution.Tests +Silmaril.Logic.Lem.Classes.Resolution.Bound.Tests +Silmaril.Logic.Lem.Classes.Interpretation.Tests +Silmaril.Logic.Lem.Inference.Tests'
```

### Membership in a recursive list arm

The [OCaml Light list difference](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L530-L534)
has a written result and two list parameters. It has no `val`.
The pinned checker infers `forall 'a. Eq 'a => list 'a -> list 'a -> list 'a`.

`Recursion.Spine.Ordered.Qualified.Membership` records the original
cons row, its two distinct binders, the visible predicate and the
ordered operands (head, list parameter). `Basis.member` requires a
frozen binary signature with the same element type, Boolean result
and one residual requirement. The ordinary recursion rule checks
both original rows, substitutes the same dictionary through self
calls and certifies descent. A pending specification takes priority.

[The linked equations](../../../Silmaril/Logic/Lem/Classes/Adapter/ListMinus/Thms.lean)
use excerpts of Bool, Basic_classes and List on both targets.
`ListMinus.value` preserves order and multiplicity for every type
assignment and dictionary. `membership_iff` identifies structural
equality of the selected method as necessary and sufficient for
ordinary difference on all inputs. The explicit equality inline with
the full predicate interpretation supplies this law. Without the
inline, the first method in the actual dictionary determines removals.

### Comparing keys in a list of pairs

The [OCaml Light lookup](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L891-L895)
has no annotations. The pinned compiler quantifies the payload
before the key. The common linker numbers variables by their first
occurrence in the arrow, giving the equivalent scheme
`forall 'k 'v. Eq 'k => 'k -> list ('k * 'v) -> maybe 'v`.

For a single structured cons head, `Recursion.Spine.Infer.propose`
can use the shared pattern constraints alongside the empty arm,
the cons arm and one monotype for recursive calls. The resulting
scheme must still have unambiguous grouping. `Qualified.KeyTest`
identifies a formal, a distinct list formal and the first field of
the original binary pair. `Basis.keyed` checks their types against
the frozen comparison and places its one requirement on the key's
parameter in the caller. The right-hand side keeps its written
operand order. The rule requires a Boolean comparison polymorphic
in one argument type. More general overloaded guards can require
an explicit signature.

For a result carrying an ambiguous tuple, the common expression
checker needs the plain scheme before specialization.
`Elaboration.Shape.QualifiedKey` accepts the declared key, or a
proof that no key was declared and that every valid key for the
unspecialized carrier is identical. A mismatched declaration blocks
recovery. The operands still have to justify the grouping of each
type argument, including the payload.

[The linked lookup theorems](../../../Silmaril/Logic/Lem/Classes/Adapter/Assoc/Thms.lean)
check the qualified scheme and the grouping at arbitrary type
arguments. The two exports of the allocated Maybe family determine
an equivalence with Option. `Assoc.value`, `first_hit` and
`nothing_iff` use the actual selected method, even if it is
asymmetric or accepts several distinct keys. `structural` equates
the linked result to ordinary lookup when the explicit inline
selects structural equality and the Lean key carrier has decidable
equality. The kernel example imports only the relevant declarations.

### Ordered list patterns and permutation tests

The four [OCaml Light declarations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1252-L1271)
have no written signatures. Three details affect their meaning.

* In `list_distinct`, the singleton row takes priority over the
  cons row. Its outer formal still denotes the whole list. In the
  cons row the same spelling denotes the tail. Each body is checked
  in its own scope. The singleton body has no access to a recursive
  result on the current list.
* `perms` tries the cons row first. Only when both components
  bind variables does the final wildcard cover exactly the empty
  list. The original wildcard and both checked expressions remain
  in `Ordered.Fallback`. A local recursive `insert` can shadow
  an opened value at a different key.
* `list_perm` is marked recursive but has no recursive call.
  `Qualified.Tests` relates the original applications to their
  visible names and operands. `Qualified.Residual` requires the
  frozen predicate and a selected dictionary tree with exactly one
  remaining class requirement. For membership of a list, the
  selected list factory determines the class on the element.
  The checker still elaborates the whole body and checks that it
  is independent of the recursive slot.

[The general row equations](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Thms.lean)
hold at every type and dictionary when the model interprets the
data and list primitives as specified. [The source example](../../../Silmaril/Logic/Lem/Classes/Adapter/Permutations/Input.lean)
uses the original four bodies, equality and membership excerpts,
and small recursive implementations of map, append and concat.
[The linked results](../../../Silmaril/Logic/Lem/Classes/Adapter/Permutations/Thms.lean)
identify the exact enumeration with `List.permutations'`, preserving
order and duplicate outputs. For every dictionary, `test_value`
compares the first input on the left with each permutation of the
second. Structural equality gives `Nodup` and `Perm`. Agreement
with `Perm` on all lists also implies structural equality, by
testing singleton lists.

```sh
lake build --wfail +Silmaril.Logic.Lem.Classes.Adapter.Permutations.Thms +Silmaril.Logic.Lem.Classes.Adapter.Permutations.Tests
```
