# Defined Lem developments

Use [`Silmaril.Logic.Lem.Development`](../../../Silmaril/Logic/Lem/Development.lean)
to reason about assertions in a linked environment. The [whole-link tutorial](lem-link-equations.md)
compiles defining equations and all selected claims and gives the exact input
test for an independently supplied target model. In [Core](lem-core.md), a
model can assign independent meanings to all the declared symbols. In a
development, the equation of each ordinary definition constrains that
assignment. For example, over an open import the following file has a
consequence from `B.p` to `B.q`.

```lem
import A
val x : bool
let x = A.input false
assert p : A.input false
assert q : x
```

[`Examples.Linked.verified`](../../../Silmaril/Logic/Lem/Development/Examples/Linked/Thms.lean)
proves successful parsing and linking with an explicit interface for `A`.
The [proof](../../../Silmaril/Proofs/Logic/Lem/Development/Linked.lean)
checks the resulting environment and both named assertions by kernel conversion.
The import contract permits either the constant true function or the identity.
With the first implementation the premise holds. With the second the goal
fails. The HOL proof uses the definition of `x` and equality modus ponens.

The [closed example](../../../Silmaril/Logic/Lem/Development/Examples/Source.lean)
uses two files in reverse dependency order. The definition `A.x = id true`
establishes `B.p`, and an internal HOL certificate gives `B.q`. Both hold
for every nominal type model. The separate [open term example](../../../Silmaril/Logic/Lem/Development/Examples/Thms.lean)
has a conclusion universally quantified over a free Boolean. It also gives a
countermodel if the defined symbol is assigned independently.

## What the institution remembers

A [signature](../../../Silmaril/Logic/Lem/Development/Defs.lean) pairs the
linker's resolved `World` with a `Contract`. The contract has an import
predicate and a presentation of HOL laws in the [induced sequent family](lem-targets.md).
A model is a Core interpretation satisfying both. Model arrows are equalities.
A sentence is a typed Core Boolean term closed over **all** its pointed type
assignments and local environments. Carriers live in Lean's `Type`, include a
distinguished element and use full function spaces. The model of nominal
type operators can vary. There is no parametricity requirement on primitives.

[`linked`](../../../Silmaril/Logic/Lem/Development/Source/Defs.lean) reads
the checked extension history of an existing [file build](lem-elaboration.md).
It pushes old laws forward, pulls import predicates back, and adds the equation
of each fresh definition or the contract of each installed primitive batch.
`append_contract` permits continuing from checked imports without replay.
Notes and changes to a preferred inline expansion leave the original
definitions, contracts and canonical symbols intact. `saved_holds` validates
a saved body at the designated runtime. For a broader contract,
`body_equation_iff` gives the separate equality to check in each model
before using that replacement. In `Examples.Open.alternate_fails`, an
inline body returning true agrees with the designated input but disagrees
with the admitted identity function at false.
`named` closes precisely the term of the claim returned by `Build.claim?`.
`named_origin` locates it in an active declaration of the input files.
`Claim.lowers` supplies the derivation in the claim's frozen scope. An
assertion, lemma or theorem label by itself contributes no law.

An embedding injects symbols at each scheme, preserves canonical keys of
ordinary declarations and [numeric families](lem-numeric.md), carries the
data/list links and laws forward and respects imports under reduct.
`Embedding.family_value` compares each family member in any admitted model
with its value in the reduct. The numeric assignment must satisfy the
declared ranges. The key retains the entire family even if distinct
assignments erase to the same Core scheme.
The functor to presentations is faithful on these embeddings. Reduct keeps
the nominal model and reads the old symbols through the embedding.
`Embedding.satisfaction` commutes with assertion renaming. `after_definition`
preserves the name and value of a body at every assignment after further
linking. For every ordinary definition job, `presents` returns a witness
to the checked lowering of that right-hand side and membership of its
translated equation in the final presentation.
File visibility and source provenance remain in the build evidence.
A manually supplied contract is a specification and can be inconsistent.

## Which models expand?

| Extension or contract | Exact scope |
| --- | --- |
| [Ordinary definitions](../../../Silmaril/Logic/Lem/Development/Definitions/Thms.lean) | `definition_iff` compares the whole table at the declared scheme, including phantom parameters. `define_image` and `define_unique` identify the existing definition extender as the unique solution over each admitted old model. |
| [Stock linker](../../../Silmaril/Logic/Lem/Development/Source/Thms.lean) | `stock_bijective` allows an arbitrary starting contract when adapter rules are absent. `closed_models` fixes the stock primitives and ranges over all nominal interpretations. |
| Designated adapter runtime | `pinned_models` and `pinned_bijective` start with the singleton runtime. Installation uses the batch's proof that its implementation equals its reference. `adapted_valid` reduces validity to `Claim.run = true` in this one model. `named_result` accepts a proved lookup in the linker's list of runtime results. |
| [Relational imports](../../../Silmaril/Logic/Lem/Development/Primitives/Thms.lean) | For a relation `R M v` between the old interpretation and a fresh table, the reduct image is exactly the admitted `M` with some such `v`. A unique table gives unique expansion. `pinned_image` shows that one pinned step covers at most the designated old runtime. |
| [Recursive groups](../../../Silmaril/Logic/Lem/Development/Recursive/Thms.lean) | `solutions` checks the actual clauses with the generated builtins fixed. Totality at every type assignment implies unique expansion. An accepted source group supplies a ranked executable witness. Equations alone do not prove termination. |

`Covers` gives a sufficient stepwise condition on a whole history. Surjective
reduct gives preservation **and reflection** of old consequences. To refute
the consequence of false from no assumptions, use `consistent` with a
witness such as `closedModel` or `adaptedModel`.

For a whole checked history `e`, [`installs e`](../../../Silmaril/Logic/Lem/Development/Source/Defs.lean)
tests for primitive batches. A source installation job can produce an
ordinary definition or just metadata. The test inspects the resulting
extension. It leaves the initial policy basis to the import contract.

* If the test returns false, `no_install_bijective` gives unique
  expansion over **every** admitted import, even under combined rules.
* With the `pinned` installation policy, `pinned_range` and
  `pinned_injective` characterize exactly which imports expand and
  guarantee uniqueness. If the test returns true, `installed_models`
  gives a singleton when the starting contract admits its runtime.
  Otherwise the final model class is empty. `pinned_bijective_iff`
  includes the empty starting contract, so use `runtime_admitted` or
  another witness to establish consistency.

In the [open example](../../../Silmaril/Logic/Lem/Development/Examples/Thms.lean),
`premise_needed` refutes unconditional validity of the old conclusion.
`pin_strengthens` proves it unconditionally after **any** later pinned
installation and exhibits an admitted model. The pin discarded the
identity implementation. `pin_not_conservative` exhibits such an extension
with a single private slot. The old assertion and its renaming still agree
on every reduct.

### Mixed histories

For any policy, [`canExtend P e Q`](../../../Silmaril/Logic/Lem/Development/Coverage/Defs.lean)
works backward from a set `Q` of final interpretations. A definition
uses its checked implementation. An installation asks for a fresh table
on the preceding model's carriers that satisfies the batch contract
and permits the rest of the history. Notes and saved inline
alternatives leave the obligations unchanged. This is a semantic
predicate. Existence of such tables may be undecidable.

The [coverage results](../../../Silmaril/Logic/Lem/Development/Coverage/Thms.lean)
apply to the actual `d.development.files.extension` of a standard client.

* `canExtend_image` identifies the reducts of the admitted models in
  `Q` with `C.admitted ∩ canExtend P e Q`. Nonemptiness with `Q = Set.univ`
  gives a consistency witness. `surjective_iff` requires **every** admitted
  import to reach this set. `bijective_iff` requires exactly one reachable
  singleton per admitted import.
* `canExtend_append` applies the suffix condition before the prefix.
  `append_surjective_iff` tests coverage of the prefix models themselves.
  This can be stronger than coverage of the initial imports.
* `entails_iff_no_countermodel` tests that no admitted import reaches
  a final model satisfying all premises and falsifying the goal.
  Separate successful expansions for different premises do not suffice.

For batches specified independently of the old symbol values,
`freshReference` fixes the new tables and the preceding carriers
at each installation. By `fresh_bijective`, a starting contract on
the prepared carriers gives unique expansion even if the old symbols
vary. This is an opt-in contract for **lowered** interpretations.
If a reference was computed from a particular preceding runtime,
using it at another interpretation requires separate validation of the
source rule. For example, a recursive group can require a different
solution when an imported function changes. Use its clause relation
to express that dependency.

In the [mixed example](../../../Silmaril/Logic/Lem/Development/Examples/Mixed/Thms.lean),
the first installation admits any Boolean function for `A.input`.
An ordinary definition makes `B.f` call it. The last installation
requires the generic interpretation of the entire extended world.
Thus the identity function is lost and the stepwise `Covers` condition
fails. Every initial nominal interpretation still expands uniquely,
and `B.f` now returns true on every input. This example supplies
its own policy on a constructed extension.

### Alternative primitive interpretations

To [validate a reinterpretation](../../../Silmaril/Logic/Lem/Development/Primitives/Reinterpret.lean)
across different carriers, `CoversInstances` checks representations of the
instances used by a sentence. They respect application, Boolean truth and the
linked primitive slots. In the [token example](../../../Silmaril/Logic/Lem/Development/Examples/Token.lean)
the new implementation uses `ULift Bool`, reverses the bit and changes the
reader accordingly. Two slot checks suffice. `reinterpret` first eliminates a batch of definitions.
For consequence, `entails_of_represented` requires one reference model per
candidate. It transports all premises to that reference and the goal back.
A rule justified only in the designated runtime still needs independent
validation if used with other primitive interpretations.

The [shallow Lem notation](lem-shallow.md) returns a native goal indexed
by a build and canonical key. `native_iff` identifies the named assertion
and transfers either a proof or a refutation. For example, the client
of the imported polymorphic composition operator has both kinds of result.

```lean
module
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Shallow.Examples

open Silmaril.Logic.Lem Development
open Shallow.Examples (project yes no yes_holds no_false)

example : (plain.room (adapted project.development)).Entails ∅ (assertion yes.claim) :=
  (native_iff yes).2.mp yes_holds

example : ¬ (plain.room (adapted project.development)).Entails ∅ (assertion no.claim) :=
  fun h => no_false ((native_iff no).2.mpr h)
```

For a history without primitive batches,
[`eliminate`](../../../Silmaril/Logic/Lem/Development/Elimination/Defs.lean)
substitutes the checked definitions in reverse order. It leaves saved
inline alternatives alone. The [reverse corridor](../../../Silmaril/Logic/Lem/Development/Elimination/Thms.lean)
maps a final assertion to this sentence over the imports. Its model map
uses classical choice to invert the bijective reduct. Substitution itself
is executable. `entails_eliminate` gives equivalence for arbitrary sets of
premises about the **final** vocabulary. This is a corridor for each
qualifying history. The graph edge `logic.lem.development.elimination`
connects two instances of the same room family, from the final
signature to the initial one.

`entails_of_imports` transfers a consequence between two contracts by
checking `CoversInstances` on the substituted sentences. Use one
reference import per candidate for all premises and the conclusion.
On common carriers, `CoversInstances.of_slots` needs equality only
at the instances listed by the binding. With different carriers use
`ToHOL.Representation.ofAtoms` as in the token example.

In the [composition client](../../../Silmaril/Logic/Lem/Development/Examples/Composition/Thms.lean),
the imports fix **only** the Boolean instance of the conditional.
The kernel checks that after eliminating `Function.comb` and `Client.neg`
this instance occurs twice and there are no opaque types to represent.
`every_carrier` gives an admitted import for every nominal model.
`native_open_iff` lifts the proof of `Client.yes` to the open contract.
For the refutation of `Client.no`, `native_of_valid` needs only admission
of the designated runtime. This weaker check works even with pinned batches.

### When a sentence avoids an installed batch

Try [`eliminate? e p`](../../../Silmaril/Logic/Lem/Development/Elimination/Defs.lean)
on each final assertion. At an ordinary definition it uses the same
substitution as `eliminate`. At a primitive batch it invokes
[`Recursion.Reify.oldTerm`](../../../Silmaril/Logic/Lem/Recursion/Reify/Defs.lean).
By `eliminate?_install`, that step succeeds exactly when the term,
including its binders and type arguments, comes from the old fragment.
Failure is syntactic. For instance, the mixed example's valid
assertion about `B.f` still mentions `A.input` after substitution.

The [transfer theorems](../../../Silmaril/Logic/Lem/Development/Elimination/Thms.lean)
give the following guarantees.

* `eliminate?_iff` identifies truth in each admitted final model
  with truth of the residual in its reduct. By `eliminate?_append`,
  project through the suffix first, then through the prefix.
* `entails_eliminate?` applies when the goal and **all** premises
  successfully project. The resulting consequence is equivalent in
  the initial room with contract `reachable P e C`. This retains
  the original laws and admits exactly the reduct image. A proof
  over all initial models also suffices. In the reverse direction
  the initial models lost during linking may falsify the consequence.
* For a named claim, `native_eliminate?` identifies its runtime result
  with truth of the residual at the initial runtime.
  `valid_of_eliminate?` lifts a native proof given representation
  of the residual instances at each reachable import.
  `native_of_eliminate?` reflects validity if the initial runtime
  has some admitted continuation, even if the final runtime is excluded.

Projection is partial, so the reverse graph corridor still requires a
history with no installations. In that case `eliminate?_eq` identifies
the two operations. For other sentences use the full model criterion
`entails_iff_no_countermodel`.

## Recursive installations

For an [accepted source group](lem-recursion.md), `q.checked` checks
a decreasing rank. Forwarding calls are possible. Use `q.total M.terms`
with `recursive_expansion`. The separate `checked_admitted` theorem
requires the stricter structural check.

[`acceptedEmbedding`](../../../Silmaril/Logic/Lem/Development/Recursive/Source.lean)
uses the names and linkage of the actual group installation with
`solutions q.group` as its primitive relation. It requires an
adapter-enabled world. `accepted_admitted` and `accepted_eq` identify
the unique solution over each admitted import with the executable
`q.expand`. By `accepted_bijective`, this **relational** step reflects
old consequences even for open imports. The default pinned policy
still requires the designated preceding runtime.

The [ranked tail-call checker](lem-recursion.md#a-changing-accumulator-and-a-quotient)
uses the designated division and guard. Changing an import can invalidate
that rank. For any group, the opt-in primitive relation
[`totalSolutions`](../../../Silmaril/Logic/Lem/Development/Recursive/Total.lean)
requires totality of the least partial graph at every type assignment
and satisfaction of the equations by the actual table.
`totalSolutions_image` gives the exact reduct image. Each admitted old
interpretation with total evaluation has one expansion, given by
`Group.extend`. Every other interpretation has none.

For a checked tail call,
[`Origin.totalEmbedding`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Coverage.lean)
applies this relation at the named installation.
`Origin.total_surjective_iff` tests coverage by existence of a natural
rank at every assignment in each admitted old interpretation.
Under that condition `total_bijective` gives unique expansion and
`Embedding.conservative` reflects consequences over the old vocabulary.
When the old contract admits the preceding runtime, `total_runtime`
supplies a model witnessing consistency even without full coverage.
`total_portable` recovers the least solution and three target witnesses
from any admitted later model. This uses the existing development rooms.
Further installation obligations can narrow the composite reduct image.

The reified clause equations use the generated builtins. To recover
the equations of the [original source bodies](../../../Silmaril/Logic/Lem/Recursion/Source/Defs.lean)
from `q.defines`, the old data symbols must have their standard meanings.
For a list case split the same holds for the old list symbols. The
recursive adapter can also lower a curried declaration to an ordinary
definition. Inspect the checked extension to tell which obligation applies.

## Continuing a development

For two checked batches `a` and `b` with matching interfaces,
[`named_append`](../../../Silmaril/Logic/Lem/Development/Continuation/Thms.lean)
describes lookup in `a.append b`. An old match returns the same assertion
renamed through `b.files.extension.hom`. A missing key falls through to
`b`. For native values, `append_value_eq` compares two successful public
lookups with the same canonical key and scheme, even through different
re-exports. The equality holds at every type assignment.
`familySpec_append` preserves the first recorded public specification
and its lexical namespace. `Build.familySpec_origin` identifies the
source declaration and the realized family profile.

With a common import contract and installation policy, `appendEmbedding`
maps into the development of **both** batches. Satisfaction commutes with
reduct. To reflect old consequences under an open contract, use
`append_surjective` with `Covers` on the suffix, then
`Embedding.conservative`. If each old model has a unique expansion through
the suffix, `append_bijective` transfers that result to the appended build.

`linkAfter_append` recovers the actual suffix of a successful
`Elaboration.linkAfter`. For the pinned contract, `linkAfter_continues`
gives a single embedding that preserves every old named assertion and
has bijective reduct. `Continues.trans` composes successive continuations.
`Continues.claim` produces a native witness at the old key, and
`Continues.native_iff` compares two given witnesses. The
[three-file example](../../../Silmaril/Logic/Lem/Development/Examples/Continuation.lean)
adds a definition, retains a proof and a refutation from the previous
client, then uses `native_target_iff` to transfer both to the restricted
HOL room. Any corridor covering the pinned model suffices.

These results apply to combined adapter policies. A union admits rules
from either component. To attribute a source job to a particular
component, check its specific premises. For instance,
[`Recursion.Source.declaredIn`](../../../Silmaril/Logic/Lem/Recursion/Source.lean)
requires an active source occurrence and `Governed` for that node.
Every direct or premise-bearing declaration rule accepting the node must
imply the recursion policy there. Inclusion of the recursion rules in
the union alone gives only the forward inclusion.

## Whole named files under the standard policy

Use the [standard client](lem-standard.md) entry point
[`Standard.linkSources`](../../../Silmaril/Logic/Lem/Standard/Defs.lean)
with a target and a list of filename/text pairs. A successful result `d`
contains the exact parse in `d.source.parsed`, the selected carriers and
rules in `d.prepared`, and the linked build in `d.development`.
For an existing AST use `Standard.linkFiles`. If a later batch declares
new carriers, first call `Standard.prepare` on **all** the files, then
start the prefix with `Prepared.start`. Preparing the prefix by itself
can select a different type model.

[`Standard.linkAfter_continues`](../../../Silmaril/Logic/Lem/Standard/Thms.lean)
gives the pinned continuation from a successful `Standard.linkAfter`.
For a different import contract, import
[`Development.Continuation.Standard`](../../../Silmaril/Logic/Lem/Development/Continuation/Standard.lean).
`standard_append` recovers the parsed suffix and the actual appended
build. Apply `appendEmbedding` and check coverage of the suffix under
the chosen contract. `standard_prepared` identifies the tables on
both sides. `standard_value_eq` compares two native lookups at the
same canonical key, scheme and type assignment.

The [worked continuations](../../../Silmaril/Logic/Lem/Development/Examples/Prepared.lean)
reuse the named files from the [shallow client](../../../Silmaril/Logic/Lem/Shallow/StandardExamples.lean).

* The list library and its first client install no primitive batch.
  The complete history uniquely expands every admitted initial model.
  The public function `Sequence.first` keeps its native value at every
  type assignment. Eliminating the definitions in `Client.nonempty` leaves 20
  primitive occurrences and no free type parameters. These
  occurrences use polymorphic schemes. With the prepared carriers,
  agreement at these instances suffices for `open_yes`. The
  contract admits a distinct table assigning the distinguished
  point to every monomorphic instance, including zero to the
  internal numeral one. This is a model of the lowered assertions.
  It need not validate unrelated source constructs.
* The second client uses Isabelle selection and declares
  `Flags.flag`. The prefix uses carriers prepared for both files.
  The history installs a primitive batch.
  `flags_models` gives the exact final model class for any initial
  contract with this pinned batch. A native proof of `Flags.ready`
  validates the translated assertion in the restricted HOL room.
  `ready_projects` shows that the definitions in this claim reduce
  to 17 polymorphic import occurrences. The fresh flag operations
  are absent. `flagsContract` uses `matchingSlots` at these occurrences
  on the prepared carriers. `open_ready` proves validity under **any**
  installation policy on this contract. For `freshReference`,
  `flags_expansion` gives unique expansion of every admitted import,
  including the initial runtime by `matchingSlots_self`.
  `Linked.named_targets` takes a proved lookup in the runtime results
  and covers the HOL4 and Isabelle/HOL rooms at `Linked.signature`.

For example, translate the open consequence to the HOL room on the
**same** import contract.

```lean
module

public import Silmaril.Logic.Lem.Development.Examples.Prepared

open Silmaril.Logic.Lem Development Examples.Prepared
open Shallow.StandardExamples (d yes)

example : (hol.I.obj (linked d.development pinned contract)).Entails ∅
    (ToHOL.sentence (assertion yes.claim)) :=
  Set.image_empty _ ▸ (hol_entails _ ∅ _).mp open_yes
```

These are instances of the existing development institution and its three
target rooms. `Linked.signature` is pinned. Unique expansion over more
general imports concerns the **lowered definitions**. Using a source
policy's component semantics there requires validation at those imports.
Standard supplies `Prepared.governsRecursion` for recursive values.
For numeric definitions, `Linked.numeric` requires an actual plain-value
installation publishing a family. `Linked.external` requires the
specified publication and canonical owner. Merely accepting a declaration
under a union of rules would not identify its implementation.

`standard_foreignSites` shows that the list of recorded foreign sites is
a prefix of the later list. The [filter](../../../Silmaril/Logic/Lem/Standard/Dispatch.lean)
includes backend module imports
and term representations with nonempty metadata. For a defined
representation outside these sites, `Linked.replacement_cases` classifies
the actual job. Use `Linked.replacement` for a publication without
families and [`Sized.linked`](lem-directives.md#size-polymorphic-function-representations)
for the selected implementation of a pending family.
Recording a backend import or replacement does not certify its
interpretation. To use facts from a foreign theory in a semantic
proof, supply the simultaneous validation required by `Target.borrow`.

For a numeric family, `Linked.specialize` can take explicit sizes and
type arguments. `family_import_eq` compares two successful imports
across an extension on common carriers. Both spellings must resolve
to the same canonical family and both ordered argument lists must
agree. A shared erased result type alone cannot identify the instance.

## Targets and proof assumptions

[`Target.lower`](../../../Silmaril/Logic/Lem/Development/Targets/Defs.lean)
lifts an existing Core comorphism. It keeps the target sentences and admits
exactly the target models whose reduct satisfies the development contract.
`Target.expansive_iff` characterizes coverage by inclusion of the admitted
source interpretations in the original reduct image. `Target.borrow` allows
additional ambient target facts if each admitted premise model has a single
expansion satisfying them all.

For a mixed history, take `Q` to be the image under `c.mod` of the
ambient models satisfying all the extra facts. Then
`all_expansions_iff` reduces the coverage hypothesis of `Target.borrow`
to excluding every reachable premise model outside `Q`.
Coverage of the initial imports alone could miss such a final model.
These tests concern existing embeddings and rooms. The existential
predicate `canExtend` supplies no reverse translation of sentences
through a primitive batch.

The [instances](../../../Silmaril/Logic/Lem/Development/Targets/Instances.lean)
give equivalence of semantic consequence for [HOL](lem-targets.md),
[HOL4](logic-hol4.md) with a vocabulary supply, and
[Isabelle/HOL](lem-isabelle.md). Each result uses coherent components or
linked tables. There is no assertion of coverage of independent backend
models or of proof completeness.

```lean
module
public import Silmaril.Logic.Lem.Development
public import Silmaril.Logic.Lem.Development.Examples.Thms

open Silmaril.Logic.Lem
open Development Development.Examples.Open

example : (hol.I.obj env).Entails
    (ToHOL.sentence '' {premise}) (ToHOL.sentence conclusion) :=
  (hol_entails env _ _).mp consequence

example : ¬ (Core.plain.room env.frag).Entails {premise} conclusion :=
  definition_needed
```

[Finite proof transfer](../../../Silmaril/Logic/Lem/Development/Targets/Certificates.lean)
uses the existing kernels. `Sequents.of_hol` and `Sequents.of_isabelle`
require a validated conclusion and hypotheses that are either presented
laws at the same binding or structurally linked premises. The Isabelle
proof uses the declared HOL axiom package. `of_hol4` checks the emitted slots
and requires hypotheses valid at every induced assignment of each admitted
premise model. `certificate` accepts the linker's sorted HOL proofs.

The [graph](../../../Silmaril/LogicGraph/Consequence/Lem/Development/Defs.lean)
registers `logic.lem.development`, three restricted target institutions,
their rooms and model-expansive comorphisms. The corridor from the bare
Core room preserves consequence. Its failure to reflect consequence is
registered at the open example.

## Reproduce and interpret the checks

```sh
make check CHECK_TARGETS="\
  +Silmaril.Logic.Lem.Development \
  +Silmaril.Logic.Lem.Development.Recursive.Source \
  +Silmaril.Logic.Lem.Development.Examples.Composition.Thms \
  +Silmaril.Logic.Lem.Development.Examples.Mixed.Thms \
  +Silmaril.Logic.Lem.Development.Examples.Token \
  +Silmaril.Logic.Lem.Development.Examples.Source \
  +Silmaril.Logic.Lem.Development.Examples.Linked.Thms \
  +Silmaril.Logic.Lem.Development.Examples.Continuation \
  +Silmaril.Logic.Lem.Development.Examples.Prepared \
  +Silmaril.LogicGraph.Consequence.Coverage.Defs"
```

These semantic statements concern successfully linked Core terms with the
given rules and model obligations. They do not certify unspecified adapters,
all Lem syntax, the upstream compiler or external prover binaries. The
[pinned compiler replays](lem.md) compare selected inputs, environments and
emission results. Such finite checks establish neither universal semantic
agreement nor coverage of alternative primitive implementations.
