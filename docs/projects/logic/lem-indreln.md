# Linked Lem inductive relations

Import [`Silmaril.Logic.Lem.Indreln`](../../../Silmaril/Logic/Lem/Indreln.lean)
for finite positive, mutually recursive rules over [Lem Core](lem-core.md). For a
given interpretation of the earlier symbols, the following describe the same
facts.

- Finite derivations by ground rule instances.
- Membership in the least family closed under the rules.
- Truth of a call to a generated, nonrecursive Core declaration.
- Truth of the expanded query in the induced sorted HOL model.

Import [`Indreln.Source.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Thms.lean)
to link a parsed declaration and use its checked witnesses and functions.
Import [`Indreln.Source.Adapter.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Thms.lean)
to install these symbols in the standard Lem file compiler.
For a child from an earlier declaration, see [separate installations](#separate-installations).
For recursive calls under a list traversal, see the
[mapped premise policy](#mapped-premises-in-ocaml-light).

## Whole premises and monotone closure

Use [`Indreln.Source.Positive`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/)
for predicate-only groups whose rules need open expressions. The
[least-model construction](lem-positive-relations.md) uses the complete
lattice of simultaneous predicate families. For example, a premise
`(forall n. seen false n)` over all naturals can first enable a rule
after infinitely many stages. Finite derivability is a characterization
for the older rule fragment.

```lean
import Silmaril.Logic.Lem.Indreln.Source.Positive.Read
import Silmaril.Logic.Lem.Indreln.Source.Positive.Whole

open Silmaril.Logic.Lem.Indreln.Source.Positive

#check readGroup?
#check Group.Agrees.contributes
#check Group.Agrees.member
#check Proposal.check?
#check Batch.generic_member
#check Batch.issued
#check site_admitted
```

- [`Group`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Defs.lean)
  indexes each rule by position. Its trees read the complete premise and
  all written arguments of the named, saturated head. Members are locals
  in header order, preceded by the rule binders in reverse order. A
  recursive occurrence can be a function value, including under nested
  binders. Names in the initial context must be distinct. The judgments
  for binder annotations and expression forms are parameters, so the
  same rules can be specialized at different size assignments.
- [`Group.Agrees`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Thms.lean)
  requires the earlier model's data and list laws, realization of the
  extension forms, and their side conditions on these very trees.
  `contributes` characterizes one application of the Core operator by
  evaluating the source at any candidate and local assignment.
  `isLeast` and `member` identify the compiled predicates by closure of
  those trees. Monotonicity is required for the **whole operator**.
  Monotone premises and stable enabled heads suffice by `monotone_of`.
- [`Proposal.check?`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Read.lean)
  replays proposed types and Core clauses through the existing expression
  reader. It checks ordinary headers, rule scopes, annotations, target,
  publication, and freshness. Success proves equality of the emitted
  clauses with the proposal. The proof of monotonicity must cover every
  assignment of the shared ordinary type parameters. The checker can
  decline a valid group, for instance if the reader runs out of fuel.
- [`policy` and `hooks`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Install.lean)
  are opt-in. The policy fixes the source forms and their value handler
  in the preceding frame. The supplier proves their realization and
  monotonicity. The installer uses the quantified Core definitions and
  proves agreement with the unique table characterized by
  `Batch.Specifies`. It accepts no proposed predicate values. Witness,
  checker and mode requests require a different installer.
- [`Evidence.tree_at`](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Whole.lean)
  identifies the trees at the original Whole operand positions.
  `reader` recovers jobs when the policy entails this interpretation of
  relation groups. `Batch.issued` also works in a mixed policy.
  `site_admitted` gives the source characterization through the actual
  suffix in every admitted pinned model, and `Evidence.canonical` tracks
  the exported names. For changed imports or carriers, re-establish
  the operand laws and monotonicity there. `Batch.generic_member`
  gives the membership law for the generic world at each such
  carrier and assignment.

### Paired source check

The [kernel regression](../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Tests.lean)
links the following three complete files and a client importing `Yes`
on both selections. The client precedes its dependency in the input.
The proofs establish that `Yes.yes` is the Boolean identity,
`Singleton.singleton` holds on **every** length-one Boolean vector,
and the named client assertion holds. The two-rule `Carry` example
passes the candidate predicate to a lambda whose parameter shadows
its name. The seed and follow rules together establish `carry b` for
every Boolean. The example supplies three monotone proposals.
Changing a premise or vector child, adding a
witness request or giving the wrong annotation invalidates these proposals.

```lem
indreln [yes : bool -> bool]
  intro : forall x. (x : bool) ==> yes x
```

```lem
indreln [singleton : vector bool 1 -> bool]
  intro : forall x. true ==> singleton [| x |]
```

```lem
indreln [carry : bool -> bool]
  seed : forall. true ==> carry true
and follow : forall x. (fun carry -> carry true) carry ==> carry x
```

The [pinned compiler](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
accepts the three groups on both targets and renames the shadowing
lambda parameter to `carry1`. Its Isabelle output keeps
`singleton [| x |]`. Its [HOL4 printer](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1231-L1232)
omits the vector delimiters and emits `singleton x`. This comparison
checks compiler acceptance and emitted syntax only. The Lean
[target theorems](../../../Silmaril/Logic/Lem/Indreln/Positive/Compile/Targets.lean)
concern the interpretations induced by the typed Core definitions.
No external prover replay or agreement with these emitted files is assumed.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Positive.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Source.Positive.Tests
```

To compare the original text, save the three snippets as `yes.lem`,
`singleton.lem` and `carry.lem` in an empty directory. With `LEM` set to the absolute
path of a built checkout at the pin, run the following there.

```sh
export LEMLIB="$LEM/library"
for f in yes.lem singleton.lem carry.lem; do
  "$LEM/lem" -hol "$f" && "$LEM/lem" -isa "$f" || exit 1
done
grep -A1 Hol_reln *Script.sml
grep -A2 '^inductive ' *.thy
```

## Compiling files

With `Silmaril.Logic.Lem` open, the following client executes the assertions
of a closed set of source files.

```lean
def assertions (t : Surface.Target) (ss : Elaboration.Sources) : Elaboration.Check (List Bool) := do
  let files ← Elaboration.parseSources ss
  let ls ← Indreln.Source.Adapter.Layouts.prepare t files
  let a := Indreln.Source.Adapter.adapter t ls.types ls.realize
  (Elaboration.linkFilesWith _ _ a.hooks files).map fun d => d.claims.map Elaboration.Claim.run
```

Use `linkSourcesWith` to retain the parser equation and `linkAfter`
to append files to a checked development with the same policy and
carriers. Prepare witness heads for future files before fixing the
type model. `adapter` composes via `Elaboration.Adapter.combine`.
`hooksIn` takes `Rules.Included` for an existing shared policy.

The [publication](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Defs.lean)
identifies each predicate, requested checker and function, nominal witness
type and constructor. The linker resolves headers, locals and earlier
globals in the declaration's scope. Installation checks the complete
list of new keys against the independent publication and rejects the
whole batch on any error. Earlier relation keys are collected from
imported and nested namespaces, including aliases. All installation
paths use `Elaboration.World.batch` to retain earlier definitions,
certified inline expansions and typed notes.

### What survives linking

- `source_relations` takes a checked development, an active occurrence
  in its input files and `OwnsRelations` for the policy. It gives
  `Realized` in the final world, including the typed rules, every
  canonical value key, a symbol map preserving the previous runtime
  and `Interprets` for the new symbols. `policy_owns` discharges
  ownership for this adapter. `OwnsRelations.union` combines policies
  when each one's `declaration` and `declarationStep` rules on
  relation nodes entail `Justified`. A component for another
  source construct can discharge this by excluding relation nodes
  from both judgments.
- `Program.predicate_value` identifies each predicate with the least
  rule-closed family. `Interprets.hol_iff` identifies the corresponding
  expanded internal HOL declaration in the induced model.
- The [generated value rules](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Generated/Meaning.lean)
  specify constructor fields, valid derivations and the stable ordered
  list of answers. `evaluate_correct` proves these requirements.
  `meaning_unique` proves uniqueness at fixed carrier isomorphisms.
  `checker_exact` and `function_spec` characterize acceptance and
  returned tuples in the least predicates. `encodeRow_injective`
  includes the witness when requested.
- [`Standard.Linked.relations`](../../../Silmaril/Logic/Lem/Standard/Thms.lean)
  specializes the source theorem to Standard. From its `Represents` witness,
  `Represents.sentences` gives a symbol map respecting the generated keys and preserving satisfaction
  of **every** Core sentence about the earlier and generated symbols in the
  designated runtime. `Standard.linkAfter_continues` preserves earlier claims.
  Given a named Boolean observation, `Linked.named_targets` equates its truth
  with model consequence in the pinned development and both target institutions.
  This transfer does not produce external prover scripts or kernel proofs.

### Carriers and execution limits

[`Layouts.prepare`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Witness/Prepare.lean)
observes the [datatype pass](../../../Silmaril/Logic/Lem/Datatype/Adapter/Setup/Check.lean)
at each active witness declaration. `Layouts.groupIn` resolves the monomorphic
header and binder annotations in the preceding lexical scope. For the head
and same-group subgoals it propagates expected types through saturated,
possibly nested constructors, lists and tuples. Only a visible constructor key can select
an allocated schema. Fields follow binder order. Repeated hints must agree.
Other value expressions wait for the linker. A local without a hint or
annotation is provisionally Boolean. The actual typed layout must match in full. Each nominal type
needs a finite tree as its point, even when the guards admit no valid
derivation. Layouts support multiple constructors and recursive children.

[The OCaml Light test](../../../tests/lem/IndrelnScope.lean) prepares the
unchanged [Caml_typedef](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1476-L1532)
and all 17 imports reported by the pinned Lem compiler on both prover selections.
It checks the ordered fields of all nine `JdomEB` constructors, including
the two `EB_vn` operands and the list inside `Typexprs_inj`. On this same
plan, `Prepared.start` links the original datatype prefix (lines 1–304)
and relation (1476–1532) with the same imports. The pinned compiler
also checks and emits both inputs. The successful focused link supplies
`Linked.relations` at this occurrence. The test applies each constructor
to its fields' carrier points and checks both returned tags. The large
runs are executable observations.

The [same test command](../../../tests/lem/indreln.py) closes
[`JdomEB.Verified`](../../../tests/lem/indreln/JdomEB.lean) by kernel
reduction on both selections. This smaller input contains the nine
original rules and 23 preceding local type declarations, with no imports.
The result gives a successful `Standard.linkSources` with
`fullPredicates`, realization at the active source occurrence and
equality with the expected witness layout. It checks the same field
order as the larger test. Whole-file linking and correctness of
external emission are separate obligations.

```sh
python3 tests/lem/indreln.py --scope
```

`ls.types base` supplies the witness types, `unit` and
[`Maybe.maybe`][result-types]. For a compiler with its own result
carriers, `ls.extend base` adds just the registered witness heads.
`Layouts.realizeIn` uses `Datatype.Agrees` on `ls.heads` and
`Results D` for the designated type model `D`.
`Layouts.extend_agrees` proves preservation on unregistered heads.
These standalone helpers accept structural fields. Standard allocates
`ls.over D` **after** preparing the datatypes. Each stored point retains
the seed's tree shape and uses field values from `D`.
[`Layouts.over_agrees` and `over_realizes`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Witness/Thms.lean)
justify `carriersOver` when allocation preserves the old heads, the
linked shape equals the proposal and all local types use only old heads.
A custom `Realizer` can instead supply isomorphisms for the full
indexed witness family. These inputs concern types only. Generated
value guarantees apply to the designated runtime. In the generic
term fold at arbitrary type models, generated auxiliaries use the
carrier point, while predicates retain their least meanings.

The automatic executor requires decidable equality for structural
argument types built from Boolean, natural, list and product types.
It first checks variable coverage and a decreasing order on members.
If a rule needs intermediate values, it checks that scheduled search
terminates on every ground input. `Schedule.model_eq` identifies that
implementation with the quantified predicates. The last strategy is
[finite instantiation](../../../Silmaril/Logic/Lem/Indreln/Generation/Finite/Thms.lean)
with at most eight Boolean locals per rule. Saturation handles mutual
cycles and locals absent from the head. Each firing removes at least
one pending ground rule. `Finite.table_iff` and `model_eq` hold for
any complete finite enumeration of the locals of conjunctive rules.

For list and option, the static check uses either covered descent or
a bound for the actual sequence of partial queries below. Without
a static certificate, the
[totality check](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Totality/Defs.lean)
tries every assignment to at most eight Boolean inputs at the proposed
height. Pure modes always require this check and unbranched singleton
success. Failure to establish totality is a diagnostic, even if a
larger bound might suffice. Finite predicate saturation alone cannot
justify enumeration of infinitely many derivations.

The [file tests](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Tests.lean)
cover recursive and unproductive groups, swapped children, duplicate
outputs, absent answers, partial pure functions, incremental imports
and composition with the recursive list-function adapter. The standard
executor rejects higher-order and nominal argument equality, including
the upstream `tc2` scheme. The common linker currently rejects inactive
groups with generated symbols. External backend execution and general
source pattern matching on witnesses remain outside this adapter.

### Logical predicates and witness checkers

Import [`Source.Adapter.Logical.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Logical/Thms.lean)
and select `Indreln.Source.Adapter.logical` in a noncomputable
development. It has the same arguments and policy as `adapter`.
`logicalHooksIn` accepts the same rule inclusion as `hooksIn`.
Both routes use `checkBatch` to check the active declaration, typed
positive rules and entire publication.

For a group without generated symbols, `logicalModel` interprets each
quantified Core declaration in full function spaces. `least_eq_logical`
identifies this table with the characteristic functions of the least
rule-closed family. It needs neither decidable argument equality nor
a terminating search. `Program.package_eq_logical` proves agreement
of the entire primitive tables whenever an executable program exists.
For a generated group, `logical_generated` guarantees agreement on
every executable success. If **any member** requests a search function,
the routes also agree on failure. Both satisfy `source_relations`.

Standard uses [`withPredicates`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Logical/Supply.lean).
Without a full predicate supply it keeps the ordinary executor.
With a supply proven equal to `Compile.quantifierModel`, it first tries
execution and can retain predicates symbolically.
`fullModel_least` proves equality with the least predicates.
`installWithFull_eq` proves equality of the whole result with
`logicalInstall`, including every error. `withPredicates_some`
lifts the equality to the adapter and hence the combined Standard hooks.
Use `Standard.mathematical t` for logical linking.

When every member has zero function requests (`NoModes`),
[`Program.checkers`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Logical/Defs.lean)
combines the quantified least predicates with the usual witnessed rules.
It requires the same complete carrier realization. Checking recurses
on the supplied finite tree. `Full.test_iff` proves equality of child
argument tuples by quantifying over all Boolean predicates on tuples.
Never execute that symbolic comparison, a quantified predicate or a guard
depending on either. Leaves with executable guards and head expressions
need no such comparison.

[`checker_node`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Generated/Thms.lean)
gives the exact result on a particular generated constructor. A successful
check requires the guards, valid children at the required arguments, and
returns the instantiated head tuple. `checker_exact` characterizes membership
by existence of a successful witness. For a small guarded nominal family,
[`Examples.Checkers.hol` and `isabelle`](../../../Silmaril/Logic/Lem/Indreln/Examples/Checkers.lean)
prove successful source linking and realization in the returned world by
kernel reduction on both targets.

`checkPlainJob` runs on a checked prefix and a planned declaration.
Success carries a proof that `Elaboration.compileWith` on that job
with the logical hooks succeeds, for any fuel and realizer.
`Batch.logical_provided` proves that each advertised key and pending
signature is supplied. The file tests certify the [upstream `tc`
and `tc2` declarations][tc] as separate sources, including the
preceding `val tc2`. They build evidence of a typed development for
each prover target. This check neither evaluates the polymorphic
predicates nor certifies the rest of `basic_defs.lem`.

## From a Lem declaration to a block

The [Lem manual §7.6](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html#inductive-relation-definitions)
describes labelled, universally quantified implications. At upstream revision
[`3802cb04b53d`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd),
the [declaration grammar][declaration] accepts an optional target selector
and [two nonempty lists][parser], each separated internally by `and`.
The first gives bracketed names and schemes. The second
gives rules of the form `label : forall locals . premise ==> name args`.
Locals may be annotated or omitted. The [typechecker][types] checks a Boolean
premise and equates the conclusion's declared type with the curried argument
types ending in `bool`. The [backend][backend] emits rules for the selected
target, including [`Hol_reln`][hol-reln] and Isabelle [`inductive`][isabelle].

The input to this API is a [linked block](../../../Silmaril/Logic/Lem/Indreln/Defs.lean).
A linker must carry out the following steps.

1. Resolve the relevant declarations and assign each member an index in
   `Fin m`. All members share a telescope of rank-one type parameters. Each
   has its own list of argument types from `Core.Ty`, including named types.
2. Give each rule a typed telescope of locals. Construct the head as an
   `Atom` with exactly one argument of the declared type at each position.
   All arguments are Core terms over the earlier fragment `F`.
3. Express the premise using `test`, `call`, `both` and `either`. A Boolean
   test may use earlier globals or higher-order locals. Occurrences of the
   current block can only be saturated positive calls at the shared type
   parameters. This excludes negation of a recursive call and passing a
   recursive symbol as an argument to an arbitrary function.
4. Decide `WellFormed` and store the proof in `Block.wf`. The block must be
   nonempty, relation names and rule labels must each be distinct, and every
   member must head a rule. These are restrictions of this interface. The
   scoped constructors already enforce typing and positivity.

## Linking a parsed declaration

Pass a declaration from [`Surface.parseFileNamed`](lem-surface.md) to
[`Source.linkDecl E w s target d`](../../../Silmaril/Logic/Lem/Indreln/Source/Check.lean).
The [file compiler](../../../Silmaril/Logic/Lem/Elaboration/Defs.lean)
supplies the earlier world `w`, lexical scope `s` and selected target.
Inactive declarations belong to the compiler's target and shadowing policy.
The hook returns a located diagnostic or an
[`Export`](../../../Silmaril/Logic/Lem/Indreln/Source/Defs.lean) indexed by
the original declaration and target. Its `linked` field contains the block,
one derivation per source rule, the checked headers and all requested modes.

- `E.types` supplies a type formation judgment and a resolver returning
  proofs of that judgment. The default uses `Elaboration.TypeOf`.
  `Types.inScope` uses `Elaboration.TypeIn` and [`Types.datatypes`](../../../Silmaril/Logic/Lem/Indreln/Source/Types/Defs.lean)
  uses the datatype elaborator's type formation rules.
  Type parameters are explicit, rigid and identical across the group.
  The reconstructed curried predicate type must equal the entire signature.
  A pending value specification must match the resulting Core scheme.
- [Ordinary expressions](../../../Silmaril/Logic/Lem/Indreln/Source/Expression/Defs.lean)
  allow variables, earlier globals, Boolean literals, applications, binary
  operators, lists, tuples, grouping, set displays and record selections. The linker
  solves constraints jointly over the head, premise and local annotations.
  It rejects residual local type variables. Direct resolution rechecks
  each term with `Inference.check`. Its `TermLinks` certificate includes
  `Elaboration.Lowers` and unambiguous recovery at the inferred context
  and expected type. Groups without search requests also have the adapted route
  described below.
- [`Positive` and `Saturated`](../../../Silmaril/Logic/Lem/Indreln/Source/Rule/Defs.lean)
  are grammars independent of the linking algorithm. A recursive call must
  occupy a whole conjunct and supply every argument. The infix `&&`
  must be unbound or resolve to `Bool.&&` at the monomorphic Boolean
  scheme. In the latter case `Conjunction.imported` certifies the
  complete truth table at the designated runtime. Hidden occurrences, recursive
  disjunction, binder shadowing and ambiguous locals are rejected.
  `Linked.source_positive` and `all_conjunctive` follow from the linking
  judgments. The linked block API also admits disjunction.
- The client must supply occupied type names and canonical earlier relation
  keys in `E`, including `E.witnessed`. A block requesting witnesses
  rejects earlier witnessed predicates as guards to avoid dropping a child.
  See [consecutive declarations](#witnesses-from-earlier-declarations).
  Generated blocks still exclude these keys from head and same-block
  argument expressions. Use `nextEnv` and
  `nextScope` for successive declarations. `lookup_rel` and `lookup_old`
  specify the new and preserved Core identities. `world` gives the
  full-predicate interpretation. `executableWorld_eq` justifies replacing
  it with `executableWorld` when a total plan is available.

The standalone hook alone does not compile a file, check preceding declarations or
certify the surface parser. It exports predicates as Core symbols. The
generated witness types and functions have a separate typed Lean interface.
Their value names are reserved in the resulting scope to prevent accidental
resolution to an earlier import.

### Linear recursion

In the [PPC multi-step relations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefSystem.lem#L42-L96),
each `trans` clause tests an earlier predicate. Each `compose` clause
also needs one recursive fact. The two message arguments in
`ssmachine_multitrans` accumulate separately via the selected `union`.
There is no zero-transition clause.

Import [`Source.Linear.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Linear/Thms.lean).
`RuleLinks.callCount` proves that counting current member heads in
the source conjuncts gives the exact number of recursive children of
any linked clause. Use a successful link to establish positivity first.
The count alone does not detect hidden occurrences.
`Linear rs rules` means every count is at most one.

`Linked.linear_iff` and `Adapter.Interprets.linear_iff` characterize
membership by a finite path of **typed facts**. The first fact must
be produced by an enabled clause with no child. Each extension takes
the entire preceding fact as its sole child and produces the head of
that clause with the same local assignment. Zero extensions still
require the first fact. The proof uses simultaneous leastness in one
direction and closure under each clause in the other. It works across
mutually recursive members and needs no search or decidable equality.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Linear.Tests
```

### Predicates with set arguments and record guards

The [first PPC Storage clause](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefStorageSubsystem.lem#L517-L526)
introduces four locals in order. The message `{Coherence_last ws}`
constrains the type of `ws`. The guard `ws = coherence_lasts s w.w_thread`
uses the field of the local write and the visible equality operation.
The six arguments keep the incoming and outgoing message sets separate.

The file hooks supply `Source.Reader` from the actual preceding world and
namespace. Standalone clients can pass it to `linkDecl` with
`go? := some reader`. `Adapter.checkBatch_preserved` keeps every successful
direct check. `checkBatch_modes` preserves even the diagnostics when
any group member requests a search function. For witnesses and checkers
without search, the reader still needs an empty exclusion list for the
particular operand. It cannot bypass an earlier witnessed dependency.

For a group without search, [`prepareTerm`](../../../Silmaril/Logic/Lem/Indreln/Source/Rule/Check.lean)
can delegate an unresolved expression containing a display, a field
selection, a numeral, a string, a lambda, a single-name quantifier,
a record, a conditional, a let, a match, a set comprehension, `=` or
an operation reserved by the surrounding policy. It checks the
**original tree** first.
`Ordinary.excludes` rules out every current member at a value reference,
including operators, dotted receivers, unused let initializers, record
bases and fields, match arms, and comprehension domains, predicates
and elements.
A field label belongs to the record namespace. A saturated call can
still occupy a whole conjunct. The same restrictions apply inside its
arguments.

`Elaboration.matrixHint` supplies only type constraints. On a ground group
without search, `inferRuleLocals` can supplement these constraints from
the premise using `Sugar.Adapter.binderTypes`. For instance, in
`s.thread_states tid` the visible selector can constrain `tid` even if
it is absent from the conclusion. The collector visits nested scopes
and uses `Namespace.fieldBinding` for selector schemes. All original
obligations remain in force and each binder must have a determined type. The file checker must then lower the entire original
expression at the required type. `RuleLinks.scoped` gives the common
ordered context, scope and annotations. `ExpressionLinks.lowers` retains
the derivation for the actual typed term. Under Standard,
[`Sugar.Adapter.origin_of_governed`](../../../Silmaril/Logic/Lem/Sugar/Adapter/Thms.lean)
gives the display's source meaning and checked elements.
[`GovernsRecords.select`](../../../Silmaril/Logic/Lem/Datatype/Adapter/Observation/Thms.lean)
identifies the named field for every assignment. Equality uses the
selected method or inline definition. No rule equates an arbitrary
method with Lean equality. The adapted route makes no uniqueness
claim about erasing type arguments from adapter-generated Core terms.

All twelve [Storage premises](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefStorageSubsystem.lem#L517-L598)
contain only guards. `Source.checkGuardsOnly rs rules` can certify this
from syntax alone. `RuleLinks.noCalls` then excludes recursive children.
For every member, argument tuple and type assignment,
[`Linked.guards_iff`](../../../Silmaril/Logic/Lem/Indreln/Source/Thms.lean)
characterizes least-predicate membership by an original clause index and
a local assignment with true guards and exactly that conclusion.
[`Interprets.guards_iff`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Thms.lean)
gives the same equivalence for the installed predicate. This does not
require decidable equality on messages or a finite state space.

The [focused tests](../../../Silmaril/Logic/Lem/Indreln/Source/Rule/Tests.lean)
kernel-check a full-predicate link with a record and two sets and the
results of a deliberately nonstandard equality instance, for both
selections. Executable tests distinguish a changed field and an empty
display and reject hidden calls, mistyped elements and ambiguous locals.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Rule.Tests +Silmaril.Logic.Lem.Indreln.Source.Rule.CompoundTests
```

The [whole-file replay](../../../tests/lem/ppc_storage.py)
checks Isabelle Storage with the 33 original imports and the printed
predicate signature. It uses the mathematical library profile and
explicit completions for partial matches and type-only specifications.
It does not evaluate the full transition relation. Pinned Lem rejects
the HOL4 import [MachineDefValue](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L116-L117)
at `lxor` before Storage.

#### Kernel check of the Storage clauses

Run the three checks from the repository root. Each accepts the path
to a local Lem Git checkout as an optional argument.

```sh
python3 -B tests/lem/ppc_storage.py
python3 -B tests/lem/ppc_storage.py --control
python3 -B tests/lem/indreln/storage.py
```

The control disables the expression reader at the original declaration.
It must stop on the first singleton at line 526, column 28. The
[third check](../../../tests/lem/indreln/storage.py) fetches the pinned
text into a temporary directory. The scoped command `lem_file` checks
the entire Storage parse and every source span in the kernel.
The [clause proofs](../../../tests/lem/indreln/Storage.lean)
then check all twelve names in order, six arguments per clause, the
incoming and outgoing displays, the opposite conditional-write
responses and the absence of recursive premises.

- `StorageRules.from_source` takes a checked Isabelle development
  containing the unchanged named text. Its policy uses the shared
  supplement selection with `List_extra` among the import paths.
  The conclusion identifies the canonical final predicate and gives
  its characterization by enabled clauses, including after later imports.
- `message_meaning` takes a linked block in a world using this policy.
  It recovers the source interpretation of each displayed argument in
  the clause's own binder context. `write_projection` takes a lowering
  of the first guard's `w.w_thread` in that context. It identifies the
  named slot for every assignment. The supplements introduce no
  competing interpretation of either form.
- `no_link` replaces the first premise by its own six-argument
  conclusion compared to `true`. It proves the altered tree admits
  no positive link in any world, even with a different reader.

The executable check witnesses successful linking of the original
34-file closure. The kernel replay proves the predicate law for
**any** such development and checks the root file's parse. It does
not reduce the link of all 34 files in the kernel. Neither check
establishes external prover correctness or PPC state-machine safety.

### The original Thread and System declarations

The [Thread](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefThreadSubsystem.lem#L798-L890)
and [System](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefSystem.lem#L42-L266)
files contain six predicate groups. They request no witness, checker or
search function. Calls to earlier groups are interpreted by the
preserved earlier runtime. A premise can require a fact from its own
group only as a saturated positive conjunct. No rule implements
negation by failure to derive a fact.

| Predicate | Clauses | Arguments | Law |
|---|---:|---:|---|
| `thread_trans` | 11 | 7 | Enabled clause |
| `ssmachine_multitrans` | 2 | 5 | `trans` followed by zero or more `compose` extensions |
| `system_trans` | 1 | 3 | Enabled clause |
| `system_trans_label` | 1 | 4 | Enabled clause with a message set |
| `system_multitrans` | 2 | 3 | `trans` followed by zero or more `compose` extensions |
| `system_label_trans` | 20 | 4 | Enabled clause with an action label |

[`ThreadRules.from_source`](../../../tests/lem/indreln/Thread.lean)
and [`SystemRules.from_source`](../../../tests/lem/indreln/System.lean)
take a checked Isabelle development containing the original file name
and text. [`PPCRules.configured`](../../../tests/lem/indreln/Transitions.lean)
uses the shared supplements with `List_extra` in the paths, the
partial-pattern policy, recursive register search and the type-only
`MachineDefTypes` signatures. `owns` proves that these policies
cannot contribute a different relation installer. Each conclusion
identifies the canonical symbol in the final world and gives an
equivalence for **every** type assignment and argument tuple.
Importing clients may follow the original file.

`StorageRules.typed_from_source`, `ThreadRules.typed_from_source`
and `SystemRules.typed_from_source` also give an
[`Indreln.Source.Syntax.Group`](#ground-rules-from-typed-source-syntax)
for each predicate. Its canonical symbol accepts exactly the tuples
with a finite derivation from the typed source, for all 49 clauses
across these three files. `Reading.ground_iff` identifies the
source instances with the child lists and heads used in the path law.
`PPCRules.source_paths` equates finite derivability with the named
path for either composition group.
The Storage theorem works with either the Storage or the System
policy, given its Isabelle selection and relation ownership.

- In `system_multitrans`, the base clause tests
  `system_trans s program s'`. The recursive clause tests that
  transition and consumes a derivation from `s'` to `s''` with
  the same program. It produces the tuple starting at `s`.
  Each extension therefore prepends a step to the represented run.
  `PPCRules.compose_iff` ties each stage to the original rule
  label, enabled tests, complete child tuple and instantiated head.
  `SystemRules.accumulation` checks that Storage composes the
  requests with requests and responses with responses. The message
  label of `system_trans_label` instead combines requests and responses.
- Thread's two storage read clauses send `{Rreq r}` and receive
  `{Rresp rr}`. They use different request builders and candidate
  tests. **Both** conclude with `T_Satisfy_read_from_storage i r rr.rr_write`.
  System's reserve clause asks for `T_Satisfy_read_reserve i r w`.
  The name in the Thread comment has no effect. The proofs check both
  trees exactly as written. They make no inference about reachability
  of all System labels. The commit clause combines three request sets
  and takes the responses from `ssresps`. `ThreadRules.message_meaning`
  recovers the source interpretation of each displayed argument in
  the preceding world under this policy.
- [`PPCRules.Acknowledge.check?`](../../../tests/lem/indreln/Acknowledge.lean)
  compares the saved candidate with the constant-true body and the
  actual typed premise with the application to local slots 2 and 3.
  Success proves that every assignment to the five locals yields an
  accepted conclusion in any interpretation of this block.
  `nonempty` supplies one such tuple. For a final group passing the
  comparison, `ThreadRules.ack_derives` derives the source head for
  each assignment. The clause sends no requests,
  receives `{Back br}` and retains the actual acknowledgement action.
  The check rejects a false candidate and reversed operands.
- `no_hidden_commit` and `no_hidden_compose` insert the respective
  conclusion in an unreachable arm of its premise. Neither altered
  block admits any positive linking, irrespective of the reader or
  preceding world.

#### Recheck the source proofs

The [kernel runner](../../../tests/lem/indreln/transitions.py) accepts
an optional local Lem checkout after the source name. It checks the
pinned file hash, generates and kernel-checks the entire located
parse, then checks the clauses, audits the proofs and replays the
compiled clause module with `leanchecker`.

```sh
python3 -B tests/lem/indreln/transitions.py Thread
python3 -B tests/lem/indreln/transitions.py System
```

The executable [acknowledgement trial](../../../tests/lem/indreln/Ack.lean)
uses the [shared PPC setup](../../../tests/lem/examples/PPC.lean)
and the 37 files named by the pinned compiler. It runs the original
Isabelle link and changes only the candidate body to `false` in a
second run. The second run must reject Thread's declaration at line 798.

```sh
python3 -B tests/lem/indreln/transitions.py Ack
```

One run of the [staged parser](../../../Silmaril/Logic/Lem/Shallow/Replay.lean)
took 202 seconds and about 5 GiB of peak resident memory for
the 43,290-byte Thread file. Storage took 109 seconds and System
took 43 seconds. These figures exclude compilation of the inputs
and checking the clause proofs.

The certificates cover each entire root parse and the laws above
for any checked development. They do not evaluate the 37-file
import closure in the kernel. The path law describes instances of
the linked clauses. It does not independently axiomatize the machine
instruction semantics,
replace the selected equality or union operations, certify an external
printer, or show equivalence to a hardware execution. The same
`lxor` import blocks the pinned HOL4 selection.

## Witnesses and functions

The [pinned generator][witness] names each constructor
`<rule label>_witness`. Its fields are the quantified locals followed by
the child witnesses in conjunct order. [`Generation.Witness`](../../../Silmaril/Logic/Lem/Indreln/Generation/Defs.lean)
indexes this family by member, including across mutual calls.
`Linked.constructor?`, `checker?` and `function?` resolve requested names
to typed indices. The linker checks collisions and the transitive
requirements on witness types and checkers at every dependency edge.
The default installer requires monomorphic generated groups.
See [polymorphic auxiliaries](#polymorphic-auxiliaries) for the opt-in route.

Given decidable equality on argument tuples, `check` evaluates guards and
checks each child's entire tuple. `Generation.node_iff` characterizes a
successful constructor. `Generation.check_valid` proves that a particular
witness succeeds exactly when it is a valid tree of rule instances.
For a parsed block, `Linked.check_iff`,
`check_core_iff` and `check_hol_iff` identify existence of a checked
witness with membership, Core evaluation and internal HOL query truth.
Soundness is by induction on the witness. Completeness uses simultaneous
rule induction and does not require termination of search.

The [mode grammar][modes] has one `input` or `output` per argument.
The last direction may omit the result specification. A witness is
appended to the projected outputs when requested. The
[reader](../../../Silmaril/Logic/Lem/Indreln/Source/Requests/Defs.lean)
checks the witness spelling and excludes bare `pure` and wrappers around
`unit`, for which the pinned [converter][converter] gives inconsistent
witness flags. Use the default or `unit` for pure choice without a witness.

| [Choice][choices] | Behavior of `Linked.execute` |
| --- | --- |
| `list` | All results in source clause order, retaining multiplicities. |
| `option` | First result, or none. All alternatives must finish in this interpreter. |
| Default pure | A single successful result in a group with one rule per member. Failure or branching is an error. |
| `unique` | Unsupported. The upstream choice operation is unimplemented. |

[`Generation.run`](../../../Silmaril/Logic/Lem/Indreln/Generation/Search/Defs.lean)
recovers locals from variable patterns in input positions, checks repeated
inputs and guards, and enumerates the combinations of solutions to fully
grounded subgoals. `Mode.Covered` decides whether these patterns suffice.
For covered modes `Mode.search_covered` and `forest_covered` retain the
head-based search and ordered Cartesian product of child derivations.
`Generation.Ranking` justifies sufficient fuel by descent on enabled
ground subgoals. [`GroundPlan.ordered?`](../../../Silmaril/Logic/Lem/Indreln/Generation/Predicate/Thms.lean)
checks variable coverage, a supplied member order and argument equality.

### Polymorphic auxiliaries

Import [`Source.Adapter.Polymorphic.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Polymorphic/Thms.lean).
Compose `Polymorphic.adapter t Q realize` **before** the ordinary adapter,
or pass its hooks to `Elaboration.linkSourcesWith`. It handles shared,
unconstrained type parameters in conjunctive groups. The source headers,
mode directions, tuple grouping and canonical names come from the original
declaration. Admission depends on the requested operations.

- **List modes without nominal witnesses.** Each requested mode needs
  `Totality.Static` at the proposed heights and the group needs a certified
  ground predicate strategy. `Polymorphic.program` also takes explicit
  heights, strategy, argument equality and result carriers. Search retains
  clause order and repeated answers.
- **Witnesses and checkers without search.** `Fixed` checks that every
  stored field type can be recovered from a closed type. `layouts` proposes
  inhabited nullary witness heads from a preliminary link. `realize` checks
  the linked shape against that allocation. `realizeIn` accepts an existing
  layout realization and result carriers. [`fixedTree`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Polymorphic/Witness.lean)
  transports the tree at every assignment, including ordered children.

Use `Q : Adapter.Full D` (e.g. `⟨Compile.quantifierModel, rfl⟩`) for
symbolic equality. File checking never needs to run it. A static search
bound does not make an arbitrary equality test or guard executable.
[`Program.generated_at`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Thms.lean)
gives the exact lookup and `Meaning` at every assignment in the designated
runtime, even after extension. `source_relations (Polymorphic.owns t)`
gives the file-level realization. [General monotone premises](lem-positive-relations.md)
have no such finite-witness or search guarantee.

The [pin](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L2055-L2069)
leaves generated function parameters rigid. The adapter resolves them by
their original spellings in the enclosing type context. This wrapper retains the required parameter.

```lem
indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x
val generic : forall 'a. 'a -> list 'a
let generic x = solve x
let a = generic true
let b = generic [false]
```

Direct `solve true` fails. A generated constructor is accessible by its
backend key in the model. The source checker rejects direct references to
it. For `Empty []`, a rule with no locals gives a nullary witness. For
`Copy x x`, storing `x` would require a varying payload in a fixed
`tree`. The adapter rejects that layout even though the pin prints it.

The [kernel tests](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Polymorphic/Tests.lean)
prove `solve x = generic x = [x]` and `verify Start_witness = Some []`
at arbitrary pointed types on both selections. The pin comparison adds
`open import Maybe` for checker emission and checks the warning about
incomplete evidence for a call under `forall`. It runs neither external prover.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Tests
python3 -B tests/lem/indreln.py --schemes
```

### Binding premise outputs

Other modes use [`Generation.Schedule`](../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Thms.lean).
For example, with `x` given, the first premise below cannot enumerate
either variable. The second binds `y`. The first can then bind `z`.

```lem
indreln [Copy : nat -> nat -> bool]
    and [Join : nat -> nat -> bool; rows : input -> output -> list]
id_rule : forall a. true ==> Copy a a
and join_rule : forall x y z. Copy y z && Copy x y ==> Join x z
```

1. [`order`](../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Defs.lean)
   starts with the locals named in input patterns. Bounded lookahead
   proposes the first schedulable occurrence, using all its known
   arguments as inputs. `order_valid` certifies a permutation and
   coverage of the entire local telescope by the end. If that proposal
   fails, `layout` tries source order with at most eight missing Boolean
   locals. `candidates_iff` proves that enumerating these slots gives
   exactly the extensions of the known assignment. Known slots may
   have infinite carriers. The final tuple check even handles
   non-injective expressions on the missing Booleans.
2. [`walk`](../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Join.lean)
   branches over the child's witnesses. `eval_known` proves independence
   of unavailable slots, including beneath lambdas. `learn_agrees`
   preserves agreement with every consistent assignment. An existing
   binding is never overwritten. Ready tests and head constraints can
   prune a branch. Final checking enforces every guard and tuple,
   including repeated variables and nonvariable output expressions.
   Children occupy their **original** slots in the resulting witness.
3. `Schedule.run_iff` characterizes the exact valid witnesses matching
   partial inputs on success. For a conjunctive block, `conclusions_iff`
   gives precisely the matching least facts. `conclusions_map` transfers
   them along a scheme-preserving map whose model reduct is the earlier
   interpretation. It makes no assertion about execution in a different
   model or with a different order.
4. `run_derivations` identifies successful search with the ordered
   joins of valid instances in every sufficiently tall forest.
   `Mode.answers_rowsAt`, `Linked.list_iff` and `execute_sound` apply to
   both evaluators. Multiplicities and first choice are relative to this
   ordering. A successful empty list refutes existence of a matching fact
   in a conjunctive block. **Depth exhaustion or a missing schedule is an
   error and gives no refutation.**

The heuristic can be optimistic about cycles. `Schedule.bounded_total`
checks the actual masks down to leaves and proves success for any
assignment with the certified mask at or above that height. For recursive
clients, `Schedule.terminates` accepts a value-dependent `Ranking`.
It requires the next request to be in the domain and strictly smaller,
including after **every** valid answer to preceding requests. Fuel must
exceed the initial rank. `ofRanking` embeds the original descent proofs.

The [Standard tests](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Schedule/Tests.lean)
exercise a body-only natural, multiple and conflicting answers, all three
supported choices, imported checkers and guarded recursion. Same-block
calls infer their input masks and enumerate all derivations internally.
These internal calls create no public mode declarations.

### Witnesses from earlier declarations

[OCaml Light's environment domain](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1536-L1550)
extends the domain of a tail with the name of its first binding.
`JdomE_cons_witness` stores `name_list E EB name`, the tail witness,
then the earlier `JdomEB` witness. A checker must reject a valid proof of
the wrong binding or the wrong tail.

#### Separate installations

Import [`Indreln.Source.Separate.Standard`](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Standard.lean)
for the opt-in installer and [`Indreln.Source.Separate.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Thms.lean)
for the contract. Given parsed files, a module path, a profile supplying
full predicates and the standard result carriers, and a proposal
`fields : Surface.Rule → Option Surface.Ty`, the [small client](../../../tests/lem/indreln/Separate.lean)
uses the following composition with `Silmaril.Logic.Lem` and
`Indreln.Source` open.

```lean
module

import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard

open Silmaril.Logic.Lem Indreln.Source

def separateClaims (t : Surface.Target) (fs : List Surface.File)
    (path : Elaboration.Key) (fields : Surface.Rule → Option Surface.Ty)
    (profile : Standard.Profile t) : Elaboration.Check Nat :=
  (Separate.prepare t fs path fields profile).bind fun p =>
  let a := Separate.extend p.codec p.supply.predicates fields p.standard.adapter
  (Elaboration.linkFilesWith _ _ a.hooks fs).map fun d => d.claims.length
```

The proposal is an arrow chain from the rule's local types to `bool`.
The datatype pass allocates a shared indexed tree shape. It installs
no relations. The linker consumes **the original files**, visiting every
rule group in its own scope. It checks the headers, all original
operands, annotations, and the exact layout of every constructor.
All slots for a current head must come from the current declaration.
Only that declaration's predicate, checker and constructor names are
published. Ordinary declarations may occur between groups and use the
generated symbols immediately.

This route supports monomorphic groups with a witness and checker for
every member, no search functions, and the [mapped positive grammar](#mapped-premises-in-ocaml-light).
Earlier witnessed premises use unqualified names at the same module
path. The predicate, nominal type and checker must all still resolve
there and carry the original request. Both value schemes must match.
`covered_excludes` justifies using the syntactic name ban on adapted
operands. If it fails to cover a path, the original key restrictions
remain. Forward calls, shadowed dependencies and unsupported uses
of witnessed predicates fail closed. Other sites use the supplied
base policy. The OCaml Light replay uses nominal recursion and the
existing mapped policy for the 15 predicate-only groups.

- `Group.make_eq` preserves all the ordered fields. `Group.run_node` and
  `Site.read_input` check the supplied earlier witness with its installed
  checker. Every component of every returned tuple must agree, as in
  [the pinned converter](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1591-L1779).
  Mapped facts have no constructor fields and must hold in the least family.
- `Group.least` uses the original typed clauses and resolved list laws.
  `Site.fixed` identifies the imported part with the earlier predicates.
  `Group.checker_range` equates successful witness existence with least
  membership, assuming range certificates for the inputs used at the site.
- `Group.next` constructs those certificates in order. Start with no
  known members. At an advertised installation in an enabled world,
  prove the used indices belong to the preceding certified list.
  The conclusion includes all its old and new members after any
  `Elaboration.Extension`. `Represents.constructor`, `Represents.binding`
  and `Pair.unchanged` track the actual canonical symbols and values
  through later definitions, scope changes and linked files. All sites
  use one codec at the designated type model.

On both selections the full replay compares the 46 issue positions
and all ordered predicate and clause names against the original file.
The [domain client](../../../tests/lem/indreln/domain_client.lem) accepts
the correct children and independently changes the second result
component of each child to test rejection. It uses proved discriminators
for two nullary constructors. `Family.Codec.with_eqs` proves the
specialized tuple equality leaves the codec unchanged. The small
regression checks the link by kernel conversion and executes its result
checks separately. It also tries forged layouts, shadowed names and
intervening bindings. The full example is an executable regression.
It has no kernel-checked whole-development certificate. The full
predicate operator and equality on arbitrary carriers need not be
executable. Stock Lem rejects both constructor clients for HOL4 and
Isabelle. No equality with emitted prover programs is assumed.

#### Typed operands and primitive inputs at the original sites

For a link using `Separate.extend` over `Mapped.extend`, give
[`Separate.Coverage.combined`](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Whole/Thms.lean)
the inner policy's `Adapter.OwnsRelations` proof, the mapped ordering
and the exact codec used to link. For example, with Standard inside both
installers the following bundle can be added to a Whole expression reader.

```lean
module

import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
import Silmaril.Logic.Lem.Standard.Thms

open Silmaril.Logic.Lem Indreln.Source

def relationBundle {t} (p : Separate.Prepared t) (level : String → Nat) :=
  Reconstruction.Whole.Bundle.ofReader
    (Separate.Coverage.combined p.standard.ownsRelations level p.codec) p.standard.types
```

For a different containing policy, compose `Owns.separate`,
`Owns.mapped` and `Owns.direct` with `Owns.union` and use `reader`.
The reader accepts relation jobs that introduce primitives. It uses the
issued justification and the operand positions of the original declaration.
Other jobs decline. Each match identifies one plan, its exact premise
and conclusion trees, and the input law of the same authorizing branch.
`scheduled` gives one such installation at any primitive relation
site and carries its meaning to every admitted linked model under
`Development.pinned`. It needs no coverage of unrelated jobs.
The combined policy can overlap.
For a successful call to `Separate.install`, `issued` proves the
separate law specifically.

In the [primitive contract](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Whole/Meaning.lean),
the preceding model supplies each imported predicate and checker.
`Closed` tests the typed source clauses, independently of witness
checking. `Checks` requires equality of the entire result at an earlier
child and checks the local fields in order. `Matches.unique` proves
uniqueness at fixed carriers, codec and preceding model.
[`Evidence.expansion`](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Whole/Inputs.lean)
proves existence as well at the designated input, provided that input
is admitted. Only `Evidence.checker_range` needs the earlier range
certificates. The proof does not assert that a frozen table remains
correct when earlier predicates or checkers change.

The [two-file kernel regression](../../../Silmaril/Logic/Lem/Indreln/Source/Separate/Whole/Tests.lean)
checks import order, two occurrences of an earlier witness, an
intervening binding, a predicate-only group and an importing claim.
It establishes typed coverage, an inhabited model and the installation
laws on both selections. It does not discharge the claim. The executable
OCaml Light replay checks all 1,306 operands at 46 distinct relation
jobs, with the same imported sources and clients as above.

#### Consecutive interval control

Use [`Indreln.Source.Chain.check f start count`](../../../Silmaril/Logic/Lem/Indreln/Source/Chain/Defs.lean)
on a parsed file. Indices count top-level declarations from zero. On
success, pass `c.file` in place of `f` to `Standard.prepare` and the
linker. `Run.original` splits the original declarations at the two
boundaries. Only the selected interval changes. The new declaration
concatenates its headers and rules in order, preserving their source spans.
Each group must be unrestricted, request a witness and checker for every
member, request no search functions, and own its rule heads. A group
may use earlier predicates in the interval as whole conjuncts. Forward
references and uses of the generated values within the interval are
rejected. Every expression still has to check in the common preceding
scope. The procedure does not move declarations across intervening jobs.

- [`Run.linked`](../../../Silmaril/Logic/Lem/Indreln/Source/Chain/Thms.lean)
  applies to an active batch in a successful development whose policy
  owns relations. It gives the symbol embedding, earlier model reduct
  and meanings in the final runtime. `Run.ordered` derives the order
  of *typed* calls from name exclusion on the original premises.
- `Run.sequential_iff` holds for any model and type assignment. The
  simultaneous least family is the unique one obtained by interpreting
  each group as least with preceding predicates fixed. This describes
  the original rules in one typed signature. It does not assert equality
  of allocations or of two independently elaborated files.
- `Run.checker_iff` identifies the checker's range with that family's
  facts. [`Adapter.checker_equation`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Generated/Thms.lean)
  applies to arbitrary nominal child fields. The parent returns a tuple
  exactly when its guards hold, every child checker returns the required
  tuple, and the result equals the instantiated conclusion.

### OCaml Light domains, indices and stores

The [pinned source](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1476-L1617)
has 46 groups, 53 predicates and 310 clauses. Of these, 38 predicates
request witnesses and checkers. None request search. Some mode declarations
in the file are comments.

[`chain.py`](../../../tests/lem/indreln/chain.py) checks these requests
and the direct child fields of all 173 constructors against both printed
prover environments. It also links focused selections with all 17 imports
and compares every installed constructor scheme to the full and focused
environments. The input always includes the original datatype prefix.

| Witness interval | Additional source definitions | Constructors |
| --- | --- | ---: |
| `JdomEB`, `JdomE` | None | 11 |
| Through `Jlookup_EB` and `Jidx_bound` | `shiftt` group and `shiftEB` | 17 |
| Through `JTtps_kind` | Also `list_distinct` | 18 |

The latter two selections also link 15 original reduction and store
clauses in `Jfunval`, `JRuprim`, `JSlookup` and `JRstore`. The last
group tests absence by universal quantification over the **earlier**
lookup predicate. The [nominal policy lemmas](../../../Silmaril/Logic/Lem/Indreln/Source/Chain/Nominal.lean)
give `OwnsRelations` under `Collect`, `Predicate` and `Mutual`. On
successful links the driver obtains `Run.linked` or `source_relations`
for the original clauses. The mathematical supply leaves nominal
equality and full quantification symbolic.

The [OCaml client](../../../tests/lem/indreln/domain.ml) exercises
nested binding, index and kind witnesses in independent groups, including
mismatched children, a duplicate parameter and a wrong kind. The emitted
whole file repeats the `shiftt` binding. Even the isolated
[`JTidxsub` checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1927-L1977)
refers to an unbound `jTidxsub` inside `List.map`. The script requires
both OCaml compiler diagnostics. A matching direct-field inventory alone
does not account for these list premises. The test runs neither prover.

```sh
python3 tests/lem/indreln/chain.py --groups 5
```

### Mapped premises in OCaml Light

The [full replay](../../../tests/lem/indreln/Chain.lean) checks all 46 groups
in `caml_typedef.lem` with the original preceding definitions and all 17
imports. For HOL4 and Isabelle it compares the **lowered** schemes of all
53 predicates, 173 witness constructors and 38 checkers to the respective
pinned compiler environments. For the 38 checkers it also compares the
source tuple boundaries.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests \
  +Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Tests \
  +Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Tests
python3 -B tests/lem/indreln/chain.py --groups 5 --full
```

The [substitution rules](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1927-L1977)
illustrate why checking the fields alone is insufficient. Their premise
has the form `List.all (fun b -> b) (List.map (fun (x,y) -> R ts x y) pairs)`.
Every row requires a derivation, yet the pin allocates **no child field**
for these calls. An empty list imposes no such obligation.

| Import under `Silmaril.Logic.Lem.Indreln` | Contract |
| --- | --- |
| [`Generation.Mapped.Thms`](../../../Silmaril/Logic/Lem/Indreln/Generation/Mapped/Thms.lean) | `verify_iff` equates the range of finite certificates with least membership for conjunctive rules and decidable tuple equality. `empty` recovers the ordinary block. `forget` preserves direct children. `check_iff` reconstructs the omitted evidence if the supplied test is exact on demanded facts. |
| [`Source.Mapped.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Thms.lean) | `Each.run_eq` uses laws for the actual scoped `List.map` and `List.all`. `Body.holds_iff` separates the ordinary premise and every required row. `Group.least` and `verify_iff` refer to the original typed source clauses. |
| [`Source.Mapped.Model.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Model/Thms.lean) | Given checked nominal codecs and full quantification, `Group.make_eq` specifies the ordered constructor fields. `checker_iff` characterizes a particular encoded witness by a complete certificate erasing to it. `checker_exact` identifies the checker's range. |
| [`Source.Mapped.Link.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Link/Thms.lean) | `Mapped.extend` composes with the file compiler. `source_relations` recovers either policy's interpretation under base ownership. A detected nested member excludes the ordinary policy by `no_direct`. `interval` then gives unique sequential leastness at the original group ranks. `Represents.checker_exact` gives the range at the requested key. `Represents.sentences` preserves satisfaction in the final designated model. |

[`Mapped.Syntax.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Syntax/Thms.lean)
extends [positive premise trees](../../../Silmaril/Logic/Lem/Indreln/Source/Syntax/Tree/Thms.lean).
The parent retains the original expression. The children of a traversal
are the list and one projection per argument, each formed by closing
that argument under the original callback pattern. `Each.read` recovers
trees emitting exactly the checked terms. `Body.tree_iff` works for any
Boolean test of recursive facts. Direct calls and rows occur in source
order, including duplicates. With `Laws` for ordinary expressions in
the earlier runtime, `Body.tree_holds` identifies this truth condition
with the scoped operations on every candidate family.

`Group.ground` uses the evaluated trees for tests, premises and heads.
`Group.derives_iff` identifies finite derivations with least membership.
`Group.certificate_iff` requires tuple equality. Given the mapped
realization, `Represents.predicate_derives` and `checker_derives` give
predicate truth and checker range at the actual keys in the later runtime.
The [kernel regression](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Syntax/Tests.lean)
checks the [original substitution callback](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1967-L1977)
in isolation under the pattern adapter. For any interpretation of
`Caml_typedef.typexpr` and any target, the facts for rows `(x,y)` carry
exactly `(t_list,x,y)`. This proves the projections for arbitrary lists
without deciding whether the resulting recursive facts hold.

The [reader](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Check.lean)
admits a whole positive conjunct with the identity test and a saturated
member call on each row. It checks the row list and each operand under
the same variable or tuple pattern. Other uses of current members inside
arguments, match arms, negations or quantifiers are rejected. The mapped
policy handles monomorphic groups without search requests.

For the interval control the driver batches the first 31 declarations (173 clauses) with
`Chain.check`. It checks backward dependencies including mapped calls.
The following 15 declarations (137 clauses) are installed individually.
This matters for [right-hand alternatives](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L3035-L3042)
and [store operations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L3822-L3850),
which negate an earlier predicate.

The pin's constructor domains propose local types. For predicate-only
groups the script requests fields in a temporary copy solely to obtain
these proposals. An annotated copy also proposes the initial carrier
allocation. The actual link uses `Chain.Run.file` with the original
headers, binders, guards and heads, and checks the layouts again.
In guards such as [`JTeq_tuple`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1910-L1914),
the [local callback hint](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Hints.lean)
proposes a result type and rechecks the original application.
This is an opt-in link with nominal recursion and the mathematical
profile. The large link's success is a runtime observation.
The policy specifies the designated runtime. Its generic table uses
carrier points outside that interpretation.

Finite verification recurses on supplied evidence. It can run when
the guards and tuple comparisons are executable. The nominal checker
uses full quantification over possible finite evidence for omitted
facts. The replay never evaluates that quantifier or claims a decision
procedure for absence. The [kernel example](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Tests.lean)
shows how dropping just one demand can admit a tuple excluded by
a closed family. These results do not certify the pin's emissions,
type inference, or a type safety theorem for OCaml Light.

#### Typing the original clauses in the linked files

Import [`Indreln.Source.Mapped.Whole.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Thms.lean).
The names below are in `Indreln.Source.Mapped.Coverage`.
At the active target, the mapped policy justifies the declaration
exactly when the contract gives extrinsic coverage (`covered_iff`).
This is also equivalent to existence of an installation with matching
intrinsic trees (`aligned_iff`). Use
`source_nested` on a selected occurrence in a linked import closure
when the base policy owns direct relations and `hasNested` succeeds.

- `Site.tree_at` uses the [direct policy's operand order](#whole-declaration-coverage).
  Each premise sees the positive calls and list traversals. Each head
  argument sees the rule binders and earlier globals. There is one
  context per position. `Site.member_slot` locates at least one rule for
  every member. `operands_eq` proves that batching preserves the
  exact list of original operands, including duplicates.
- `Site.earlier`, `reduct` and `canonical` follow the actual extension
  and any continuation for both old symbols and generated keys.
  `Site.laws` recovers the primitive laws in the preceding frame.
  `Site.unfolds` gives the rule equation on the chosen trees.
  `Site.accepts_iff` characterizes the installed predicate by finite
  derivations from those same trees.
- `reader owns level` handles detected sites. `combined owns level`
  accepts every authorized relation job under the joint policy.
  `nested_matches` forces a mapped reading for every aligned choice
  at a detected site. Elsewhere the contract retains both possibilities.

On each selection the grouped replay checks the [pinned input law](#varying-the-inputs-of-a-mapped-group)
at every relation job. The first batch has 724 operands. The two later
detected sites, `JM_matchP` and `JM_match`, have 36 and 48. Across
all 16 jobs the combined reader accounts for 1,306 premises and head
arguments. This run checks only relation installations. Other declarations
and ordinary expressions need their own [source contracts](lem-coverage.md#typing-every-selected-source-site).

The [small kernel regression](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Tests.lean)
uses reduced library fixtures. On both targets it certifies a batch
containing a four-operand witness group with repeated rows. The
importing file saves a predicate application and asserts the result.
`Justified.joint` gives one model of the installation law and the
saved equation over the chosen imports, for Isabelle and for HOL4
with any supplied vocabulary. The test checks the claim's typing.
It does not assert its truth.

#### Varying the inputs of a mapped group

Import [`Indreln.Source.Mapped.Whole.Inputs.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Inputs/Thms.lean).
In `Indreln.Source.Mapped.Coverage.Inputs`, fix the nominal carriers,
the declaration-time resolutions and the witness and result codecs.
[`Operations`](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Inputs/Defs.lean)
requires the standard data and list primitives, the certified values
of the scoped `List.map` and `List.all`, and preservation of a
resolved Boolean conjunction. Earlier predicates can vary.

- `least` and `facts_eq` identify closure on the typed clauses with
  the least family computed from direct calls and ordered row demands.
  `node_iff` separates the guard, direct subwitnesses, required rows
  and conclusion. Re-evaluate the list and every projection in the
  preceding model. An earlier guard cannot supply a missing row.
- `checker_iff` characterizes a particular encoded witness by a
  finite certificate that erases to it. `complete` identifies the
  range with least membership. `expansion` gives a unique model over
  a given admitted input in the sum with the group's fragment.
  The implementation uses full mathematical quantification. No
  executable search mode or decision of non-membership follows.
- `frozen_iff` tests whether the designated table still works.
  In addition to `Operations`, require equal least families and
  equal certificate results for **each witness of a requested
  checker**. Agreement on guard values, head and direct argument
  tuples, and ordered row demands suffices (`same_of_evaluation`).
  `fresh_iff` applies the criterion to canonical symbols with no
  saved bodies under `Development.freshReference`.

`issued` and `opaque_keys` discharge the batch and absence checks
for a successful `Mapped.install`. The declaration policy alone
promises the runtime values and keys. `Inputs.reader` checks the
actual batch and the nested-call detector. `pinned_iff` and
`site_admitted` justify one reading in every admitted final model
under `Development.pinned`. `Inputs.combined` keeps the input law
of the side supplying the trees, including the [direct law](#primitive-inputs-for-a-direct-relation-group).
At a detected nested site, `nested_union` proves the stronger law
for **every** authorizing component by excluding direct authorization.

The [separation test](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Inputs/Tests.lean)
varies `A.input` from constant true to identity. The seed still
derives exactly `R true`. One witness loses the guard
`A.input false` despite both rows being derivable. Another keeps
the guard `A.input true` but requires the underivable `R false`.
The frozen batch satisfies `freshReference` and violates the new
specification.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Tests
```

#### Using a checker in another file

For a checker, the result inside `maybe` is unit, a single
argument, or one tuple of all the arguments. Each argument keeps its
own grouping. For example, three Boolean arguments and two arguments
of types `bool` and `bool * bool` have the same lowered result carrier.
Only the first accepts the pattern `Just (x,y,z)`.

[`Adapter.checkerKey?`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Defs.lean)
reads the predicate header in the declaring scope and checks erasure
against the generated carrier. It stores a key only for ambiguous carriers
with a checked source grouping. [`publication_schemeKey` and `installed_slot`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Thms.lean)
recover the original request and type evidence and describe both local
and exported lookup, including precedence of prior specifications.
The [kernel regression](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Result/GroupingTests.lean)
checks acceptance and rejection through `Standard.linkFiles` on both targets.

Pinned Lem emits the [client that takes a substitution witness](../../../tests/lem/indreln/idxsub.lem)
on both selections. It rejects the [client that constructs one](../../../tests/lem/indreln/idxsub_client.lem)
at `JTinxsub_tuple_witness`. The pin [registers the constructor](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1527-L1563)
with the [default empty target set](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L135-L154)
for [value references](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1211-L1225).
Silmaril makes those constructors callable. The full replay requires the
pin's diagnostic and runs both clients after the original link. It checks
all components returned by `JTidxsub_check` for `TE_any`, an empty
`TE_tuple` and `TE_constr [] TC_int`, plus a mismatched tag.
These cases need no omitted evidence or symbolic equality.

#### Using a generated function in another file

[Pinned Lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1374-L1407)
curries the input positions in declaration order. It collects the output
positions in the same order and appends the witness, if requested, before
forming the result. Empty output gives unit, and a single output keeps
its own type. The choice determines the outer wrapper.

[`Adapter.functionKey?`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Defs.lean)
uses the checked original header and mode to recover ambiguous groupings
at the declared type parameters. The shared position projection also determines
the generated Core carrier. [`modeShape_lower` and `modeShape_item`](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Result/Keys/Thms.lean)
prove that lowering each field and lowering the complete grouped type
give the same carrier, at every arity. `publication_schemeKey` covers
both sources of extra keys. `publication_checkerKey` now specializes
it to groups that request no functions. Unsupported annotations produce
no additional key.

The [two-file tests](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Result/Keys/Tests.lean)
interleave inputs and outputs. Both target selections distinguish
`list (bool * bool * bool)` from `list (bool * (bool * bool))`.
Exchanging the clients causes a grouping error. To compare with the
pinned compiler, save the two strings as `a.lem` and `v.lem` and run
`lem -isa -print_env a.lem v.lem` and `lem -hol -print_env a.lem v.lem`.
The printed `rows` and `saved` types agree in both cases, and the pin
rejects both exchanged patterns. In the separate witnessed example,
Silmaril checks a three-field match that includes the witness. Both
pinned selections report `unbound variable: A.certs` in this client.
The type law applies to the specified mode without promising that the
pinned compiler exports every requested name.

### Earlier blocks and constructor inverses

An earlier predicate without a witness type can serve as a guard in the current block. It can constrain
unknown Boolean slots. For example, suppose `A.P` takes a natural and
a Boolean, and has no public mode.

```lem
import A
indreln [Q : nat -> bool -> bool witness type W; check verify;
             rows : input -> output -> list W]
ext : forall n y z. A.P n y && A.P n z ==> Q n z
```

The constructor stores `n, y, z` and has no child fields. Distinct
satisfying locals yield separate rows. Multiple earlier derivations
of the *same* fact have no effect. A same-block call, in contrast,
stores its own child and retains that child's multiplicity. The
[tests](../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Schedule/Tests.lean)
check this distinction through a qualified module alias on both targets.
Residual Boolean assignments are enumerated in telescope order, false
before true. An unconstrained natural cannot be enumerated this way.

For infinite carriers, a typed client can provide a
[`Schedule.Planner`](../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Join.lean).
It proposes a `Recipe` per rule and input tuple. The seed can invert
constructors, the order schedules recursive children and `finish` can
use their answers to query an earlier producer.

- `runWith_sound` validates every returned tree even with an incomplete
  plan. `Complete` requires a permutation of the children, a matching
  seed for every assignment satisfying the head inputs and guards, and
  inclusion of every such assignment in the final completions consistent
  with the known slots. This local proof uses no recursive judgment.
  With it, `runWith_iff` characterizes **all** matching trees on success.
  For conjunctive rules `conclusionsWith_iff` characterizes least facts.
  A missing recipe is an error. A missing seed can discard the clause
  only with the coverage law when proving absence.
- `RankingWith.solve` uses a domain and a natural measure decreasing
  on every actual child request and returns the successful run as
  evidence. Termination alone does not prove coverage.
  `Mode.outputsWith_iff` gives the usual input, output and witness
  projections. `runWith_derivations` identifies the stable ordered
  forest **for that plan**. Arbitrary candidate lists can have duplicates.
  `runWith_length_le_one` rules out even duplicate occurrences under
  `SingleBranch`. For each query at most one clause may have a seed and
  its completion must produce at most one candidate per assignment.
  Standard uses `inferPlan`, with coverage proved by `infer_complete`.
  Custom plans do not change the specification of installed functions.
- [`unapply_inv`](../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Recovery.lean)
  turns a certified constructor view, including a
  [realized datatype view](../../../Silmaril/Logic/Lem/Datatype/Patterns/Thms.lean),
  into a partial inverse. Compose inverses with
  `Function.IsPartialInv.comp`. `invert_input` recovers a payload at a
  supplied tuple position. `invoke_iff` relates an earlier search to
  a mapped predicate guard when the later model reduces to the
  compiled earlier interpretation. `conclusionsWith_map` transports
  the least facts with unchanged carriers.

The [pinned generator][schedule] selects compatible generated modes,
inverts constructors and uses equations to bind variables. Standard
does not yet discover general inverses, equation solvers, earlier
producers over infinite carriers or value-dependent rankings from source.
Schedule discovery is incomplete.

## Leastness and derivations

Fix a type interpretation `T : Core.TypeModel`, an earlier term model `M`, and a type assignment
`δ`. A fact pairs a relation index with an argument tuple. `Relations T σ δ`
is the pointwise lattice of sets of those tuples. The body of the recursion
takes a set of rules and one candidate family. It produces each head whose
premise holds for some assignment of the rule's locals.

[Theorems](../../../Silmaril/Logic/Lem/Indreln/Thms.lean) prove joint
monotonicity and Scott continuity in the rule set and candidate family.
Conjunction needs a common upper stage for its two witnesses in a nonempty
directed set. `continuous_solution` uses the
[parameterized fixed point](../../../Silmaril/Semantics/Domain/Parameterized/Thms.lean)
to obtain continuity in the rule set. `Block.denotes_eq_iSup` gives the union
of finite iterates from the empty family.

- `Block.isLeast`, `induction` and `strong_induction` apply to all members
  simultaneously. Strong induction gives both membership and the invariant
  at recursive premises.
- `Block.chainClosed` proves closure under increasing countable chains.
  `admissible_iff` says the set of rule-closed families is Scott admissible
  precisely when no premise is enabled at the empty family.
- [`Block.ground`](../../../Silmaril/Logic/Lem/Indreln/Ground/Defs.lean)
  evaluates the tests and records the recursive premises in order.
  [`immediate_iff` and `derives_iff`](../../../Silmaril/Logic/Lem/Indreln/Ground/Thms.lean)
  identify one unfolding and finite derivability in `Semantics.SOS`. The
  correspondence is proved by induction on premises.

### Ground rules from typed source syntax

Import [`Indreln.Source.Syntax.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Syntax/Thms.lean).
The [source clauses](../../../Silmaril/Logic/Lem/Indreln/Source/Syntax/Defs.lean)
are indexed by the original located rules. A clause carries the ordered
types of the written locals and checks their names and annotations.
Each test and argument retains its [typed expression tree](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Defs.lean).
A recursive call names a member, supplies its full argument list
and appears as a whole conjunct. Parentheses, blocks and the
resolution of `&&` survive. `links_iff` proves that the emit image
of this syntax is exactly `RuleLinks`. `read` chooses one such
reading for a linked group. The equivalences hold for every exact
reading. They require neither unique typing nor a complete parser
or inference algorithm.

`ground` evaluates the source trees. Each assignment passing the
ordinary Boolean tests contributes one rule with the instantiated
child facts, in order, and the instantiated head. Duplicate children
are retained. Different instances yielding the same ground rule
give one element of this set.

| Theorem | What agrees |
|---|---|
| `Reading.ground_iff` | Membership and the exact list and head in `Linked.Produces` |
| `Reading.ground_eq` | The source set and `Block.ground` |
| `Reading.derives_iff` | Finite source derivability and membership in the simultaneous least family |
| `Reading.witness_iff` | Source derivability and existence of a valid finite witness |
| `Reading.query_iff` | Truth of the expanded query in induced sorted HOL and derivability of the evaluated source atom |

[`Syntax.Tree.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Syntax/Tree/Thms.lean)
reconstructs an entire premise as one typed expression in the earlier
world. A new relation is absent from the earlier globals. Its positive
application has one typed child for every written argument. A checked
conjunction has two ordered children. Ordinary tests retain their
installed expression trees. Given **any** Boolean predicate on ground
facts, `Premise.tree_iff` identifies the value with the ordinary tests
and membership of all demanded facts in that candidate. With the
primitive laws, `Premise.holds_iff` gives the same truth condition as
the emitted premise. This applies before taking a least fixed point.
`operand_iff`, `atom_iff` and `premise_iff` recover individual trees
without assuming that the entire group uses this grammar.

For an arbitrary earlier model, `Laws` requires the designated data
and list primitives and the expression handler's `Realizes` law for
the given type assignment. A split conjunction has logical conjunction
semantics. Resolution of an imported `Bool.&&` as conjunction is
checked at the declaration-time runtime. Other globals keep their
values in the chosen model. The default extension handler uses the
licensed operation in its original frame with the checked children.
An independent interpretation of an extension requires its own
`Realizes` proof. In particular the rule theorem does not give a new
specification for an opaque foreign operation.

For a checked development use `Syntax.source_relations` with
`OwnsRelations`, an input occurrence and its selection. The resulting
`Group` retains the policy active before installation and the equality
of the adapter's frame with that earlier frame. `Group.laws` discharges
the primitive and default handler obligations. `Group.canonical`
identifies the final key, and `Group.accepts_iff` proves that its
predicate accepts a tuple exactly when the source instances derive it.
This includes later importing files, arbitrary type assignments and
function-valued operands. It requires no search strategy or decidable
equality. This API covers the `RuleLinks` grammar. Traversals that
apply a new relation in a callback need separate positivity and
grounding rules.

The [regression](../../../Silmaril/Logic/Lem/Indreln/Source/Syntax/Tests.lean)
proves `Q true` using two occurrences of `P true` and excludes
`Q false` despite its self-loop. It kernel-checks both Standard links
of the original declarations and an importing client. The executable
checks the client's two claim results on each target.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Indreln.Source.Syntax.Tests'
```

### Whole-declaration coverage

Import [`Indreln.Source.Coverage.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Coverage/Thms.lean)
for the direct relation policy's [whole-source](lem-coverage.md) contract.
Use `Coverage.ready f enabled owns source authorized` on an installation
step in a typed script. The inputs are the step's actual extension and
authorization, the active policy, its `Adapter.OwnsRelations` proof and
the original declaration's relation form. `source_ready` recovers such
a step for a selected source occurrence in a checked import closure.
`aligned_iff` and `covered_iff` also work with a site-specific
`Adapter.Justified` proof when the policy admits multiple grammars.

- `locate_bijective` and `locate_expr` identify the ordered operands
  with pairs of a clause index and an optional column. The premise
  comes first, followed by the head arguments. Identical operands
  occupy distinct positions.
- `contract` retains the active headers, publication, requests, previous
  frame and one exact reading of the linked clauses. `law` requires the
  installation's **chosen trees** to be those of that reading.
  `Evidence.operand` removes the frame and source-index casts.
  `populated` gives a positive operand count. `single` gives one open
  context per position with the rule's original locals and rigid
  parameters. There is no restriction to particular type assignments.
- `Evidence.earlier` and `reduct` identify the action of the actual
  extension on previous symbols and the simultaneous assignment to all
  old and new primitives after any continuation. `canonical` includes
  generated constructors, checkers and search functions. The designation
  of these carriers and the adapter's interpretation laws are essential.
- `Evidence.unfolds` tests the complete premise in the installed
  assignment and evaluates the corresponding head. `accepts_iff`
  singles out the least solution by finite derivations from those same
  source clauses. `immediate` also describes one step in an arbitrary
  candidate, which need not satisfy the rules.

`Coverage.install?` handles relation jobs. `Coverage.reader owns`
pairs it with the ordinary reader for definitions and claims. The
reader declines other installation kinds. A client with additional
adapters can compose the contracts and reuse the installation callback.
For positive calls under list traversals use the
[mapped contract and combined reader](#typing-the-original-clauses-in-the-linked-files).
These results do not certify new interpretations of foreign functions
or external target printers.

The [regression](../../../Silmaril/Logic/Lem/Indreln/Source/Coverage/Tests.lean)
kernel-checks all jobs on HOL4 and Isabelle for the pinned
[`tc` declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_defs.lem#L18-L24)
with `Standard.fullPredicates`, and for a generated predicate,
witness, checker and two-output list function with an importing client.
The eight higher-order operand positions include both occurrences of
`x` in the first head. Swapping the two Boolean outputs reverses the
client's first two answers and leaves the disabled input rejected.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Coverage.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Source.Coverage.Tests
```

The optional [PPC replay](../../../tests/lem/indreln/Ack.lean)
runs the installation callback with the pinned input law in the supplemented Isabelle System
link. It checks the order, rule counts and operand counts for all seven
groups. There are 84 operands in Storage, 88 in Thread and 129 in
System. This executable replay checks the selected relation jobs in
37 original imports. It makes no whole-development coverage claim
for the other jobs in those imports.

```sh
python3 -B tests/lem/indreln/transitions.py Ack
```

#### Primitive inputs for a direct relation group

Import [`Indreln.Source.Coverage.Inputs.Thms`](../../../Silmaril/Logic/Lem/Indreln/Source/Coverage/Inputs/Thms.lean)
to use [the installation policy on primitive inputs](lem-standard.md#when-every-installation-has-a-source-contract).
`Inputs.meaning` requires alignment and checks the same model against
every reading that gives the chosen installation. The previous
interpretation is the reduct along the actual symbol map. The
new predicate at each type assignment is the characteristic function
of finite derivability from the chosen source trees. All generated
operations share one realization of their witness and result types.

- `Inputs.batch` uses a fresh canonical predicate with no saved body
  to prove that an aligned job introduces primitives. `pinned_iff`
  equates its pinned input law with `Coverage.law`. The designated
  input is admitted starting from `Development.fixed`. The initial
  runtime and its extension also give witnesses for `designated`.
- `Inputs.reader owns` adds the input law to the ordinary coverage
  reader without extra parameters. `source_admitted` locates an
  installation for an active source group in an actual schedule.
  It works for every admitted final model under pinning, including
  mixed developments with other jobs outside this reader's scope.
- Under standard data and list operations, `predicate_only` identifies
  the unique predicate table with the earlier Core compilation.
  `expansion` gives a unique extension of each admitted preceding
  model in the resulting primitive contract. Earlier operations and
  nominal carriers may vary. For generated symbols, `generated_table`
  gives uniqueness at **fixed** witness and result encodings. It
  requires argument equality, ready modes and the existing totality
  checks for the new preceding model. No assertion about other
  encodings or unchecked search follows.
- Pinning just the new symbols preserves their table by `reference`.
  For predicates alone, `fresh_iff` shows this works exactly when the
  least family is unchanged at every type assignment. `frozen_of_map`
  supplies a sufficient check on syntax and imports. The block must
  factor through a fragment whose interpretation did not change.

The [kernel tests](../../../Silmaril/Logic/Lem/Indreln/Source/Coverage/Inputs/Tests.lean)
vary the primitive in `A.input false ==> P true` between constant true
and identity. Both choices admit a unique recomputed table. The
fresh-reference policy retains the original table and violates the
input law on identity. A separate two-file Standard link includes
a witness, checker, list function and imported definition. The test
proves the exact export and claim order. It gives one model in each
internal target institution that satisfies the equations and the
source contract, accepts `hit` and rejects `miss`. This result does
not verify an external printer.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Tests
```

## Core declarations and internal HOL

[`Compile.definitions`](../../../Silmaril/Logic/Lem/Indreln/Compile/Defs.lean)
produces ordinary `Core.Definitions`. At arguments `xs`, the body for member
`i` asks whether **every** family of curried Boolean predicates closed under
**all** clauses accepts `xs` at `i`. The body binds its arguments, the candidate
predicates and then the locals of each rule. The [binder operations](../../../Silmaril/Logic/Lem/Indreln/Binders/Defs.lean)
preserve input order while shifting Core's nearest-binder indices. Application
and predicate representation use [Core's curried functions](../../../Silmaril/Logic/Lem/Core/Curried/Thms.lean).

[`relations_characteristic`](../../../Silmaril/Logic/Lem/Indreln/Compile/Thms.lean)
shows that every indexed family has a curried representative. This uses
classical Boolean characteristic functions and full function spaces.
`Compile.value_eq` identifies the generated function with the characteristic
function of the least predicate. `Compile.extend` keeps the earlier symbols
and hides the auxiliary conditional and quantifier symbols. `Compile.invoke`
calls the generated global in a later Core term. `Compile.query` inlines its
body. Both have the same membership test.

[`ToHOL.declaration` and `query`](../../../Silmaril/Logic/Lem/Indreln/ToHOL/Thms.lean)
return checked HOL terms. [Quantifier expansion](../../../Silmaril/Logic/Lem/Indreln/ToHOL/Defs.lean)
tests equality of a predicate with the constant-true function. The family
interpretation, earlier globals and Boolean conditionals have the induced
Core meanings. The unused quantifier slot may have **any** interpretation.
`eval_declaration_iff` and `eval_query_iff` give exact evaluation.
`sound` transfers an internal kernel proof between expanded calls in a common
context. `holds_of_proves` transfers it to universally closed Core assertions
about the globals in the generated interpretation.

For a scheme-preserving map of earlier fragments, [`Compile.holds_map`](../../../Silmaril/Logic/Lem/Indreln/Transport/Thms.lean)
proves the satisfaction condition for **any** Core sentence over the extended
fragment. The map fixes the type interpretation and the block's new symbol
identities. Injectivity is unnecessary.

These are semantic results in full, pointed models. The generated predicates
need not be computable. Restricted predicate spaces require a separate
representation argument. The translation does not certify external backend
output, construct HOL kernel proofs of the introduction rules, or establish
an institution comorphism for the entire source language.

## Upstream examples

The [linked inputs](../../../Silmaril/Logic/Lem/Indreln/Examples/Defs.lean)
and [characterizations](../../../Silmaril/Logic/Lem/Indreln/Examples/Thms.lean)
cover all inputs, including failed queries.

| Fixture | Interpretation and result |
| --- | --- |
| [`indreln.lem`][even] | Two successors implement `n+2`. The commented mutual example is given explicit signatures and labels. The two HOL predicates recognize residues 0 and 1 modulo 2. |
| [`indreln2.lem`][arith] | The declared Peano type has a distinct nominal identity with carrier `Nat`. `Z` and `S` denote zero and successor. Multiplication calls the generated addition global. `hol_mul_iff` identifies the result with ordinary multiplication. |
| [`basic_defs.lem`][tc] | The polymorphic `tc` base tests `r x x`. Transitivity adds no off-diagonal pairs. The exact result is `x = y ∧ r x x = true`. |

### Peano mode and pinned comparison

The original [`indreln2.lem`][arith] requests **no functions**.
The pinned HOL4 and Isabelle output renames the local type to `nat0`
and declares two predicates. OCaml emits the datatype and comments
out the predicates. Standard links the unchanged file on both targets
under the mathematical profile. The comparison below uses the unchanged
pinned `bool.lem` and a `Pervasives_extra` facade containing just
`include import Bool`. It checks the two active installation jobs,
the nominal schemes and `Linked.relations` for both source occurrences.
The kernel check below proves success with this facade.

[`BuiltinNat`](../../../Silmaril/Logic/Lem/Elaboration/Signature/Defs.lean)
requires that no visible type or frozen binding shadows the spelling.
`Indreln2.nat` has its own nominal head. Qualified lookup and subsequent
datatype fields respect this binding. The recursive natural number match
checker validates typed scrutinees and literal patterns in the current
scope, even when the specification preceded an open. The Core natural type
remains available outside the open module. The executable profile still
requires equality for the nominal predicate arguments.

[`Examples.Arithmetic`](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Thms.lean)
supplies an explicit executable mode for the two **already typed** blocks.
Both generators recurse structurally on the second input. In `mulN` the
recursive result supplies `p` and the earlier addition supplies `q`.
`runtime_eq` proves equality with the entire earlier interpretation.
`addition_checked` and `multiplication_checked` certify the witnesses
for all inputs. The corresponding `_complete` theorems characterize
the unique result values in the least predicates. The comparison below connects these blocks to the parsed file.

The [scheduled version](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Schedule/Thms.lean)
uses the general join interpreter. `addPlan` and `mulPlan` invert
`S` on the second input and use that input as the decreasing measure.
`mul_complete` accepts **any** list producer covering the earlier least
addition facts. Here the producer is `addRows`, computed by the first
schedule. The original guard is still checked. `add_run` and `mul_run`
prove success at fuel `b+1`. The `_trees` theorems identify all checked
witnesses. `addRows_eq` and `mulRows_eq` prove exact singleton
lists `[a+b]` and `[a*b]`. `addTrees_eq` and `mulTrees_eq` prove
that even the entire trees agree with the independent structural
construction. These are explicit internal plans.
Neither function is requested by the original source.

#### Reconstructing the arithmetic in the final world

Import [`Examples.Arithmetic.Source.Linked`](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Source/Linked.lean).
Given `ok : Standard.linkSources t ss full rr profile = .ok b`, use
`Examples.Arithmetic.linked? ok`. Success carries both reconstructed blocks,
the job suffix and equality with **`b.development.world`**.
`linked_outputs ok h` takes `h : (linked? ok).isSome` and identifies
the four canonical keys `Z`, `S`, `add` and `mul` under `Indreln2`.
Let `N k` be `k` applications of the installed `S` to the installed `Z`.
For inputs `N a, N b` and **any** nominal output `z`, the corresponding
predicate is true exactly when `z` occurs in the scheduled result list
mapped by `N`. The lists are the singletons `[N (a+b)]` and `[N (a*b)]`.

[`add_numerals` and `mul_numerals`](../../../Silmaril/Logic/Lem/Indreln/Examples/Thms.lean)
work in every interpretation of the constructors. If two indices give the
same element, adding or multiplying by the same index preserves that equality.
Induction on the rules therefore gives a unique result even when numerals repeat.
Reflecting equality of indices would require injectivity of `N`. No surjectivity,
carrier isomorphism, or interpretation of generated OCaml is assumed.

The check has three reusable parts.

- [`Source.Comparison.reconstruct?`](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Defs.lean)
  reruns `checkBatch` and compares the ordered typed block with a reference
  mapped into the preceding fragment. It checks telescopes, labels, slot
  indices, applications and every type argument. `indexed?` compares
  arguments at equal finite indices before transporting the block.
  This avoids reducing a cast by equality of context functions.
  `rename_eq` identifies the computed slot map with transport of the
  identity map. The published names
  identify even earlier predicate symbols by `Adapter.symbolEq_iff`.
  [`Reconstructed.model`, `runtime` and `holds`](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Thms.lean)
  give the reduct and satisfaction laws for predicate-only installation.
- [`Reconstructed.prepend`](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Standard/Thms.lean)
  proves the Standard compiler equation for an installation followed by
  a checked continuation. It requires full predicates and checks that
  competing handlers decline the job with the actual expression checker.
- [`Standard.linkSources_executed`](../../../Silmaril/Logic/Lem/Scheduling/Execution/Standard.lean)
  recovers each file's compiler equation, preceding world, hooks and fuel.
  [`Chain.certify?`](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Source/Standard.lean)
  checks the two-job suffix at the actual prefix. The second comparison
  uses the first installation's symbol map. [`Chain.holds`](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Source/Thms.lean)
  transports any Core sentence over the two successive extensions.

This specialized checker expects `Indreln2` last, with only installation
jobs before the pair. An opaque symbol, a different syntax or a competing
handler can cause rejection. The differential test replaces the base result
and separately swaps the earlier addition inputs. Both variants link yet
fail comparison. Rejection alone gives no semantic counterexample.

#### Literal source proofs

[`Examples.Arithmetic.Literal.hol` and `.isabelle`](../../../Silmaril/Logic/Lem/Indreln/Examples/Arithmetic/Source/Literal.lean)
prove that `Standard.linkSources` **succeeds** with `some Standard.fullPredicates`
and that its final world satisfies `Outputs`. Both proofs use the exact
arithmetic file, `include import Bool` as `Pervasives_extra` and the
conjunction declaration and definition from `bool.lem`.

The [driver](../../../tests/lem/indreln.py) checks the arithmetic literal
against the pinned bytes, substitutes the **complete** original `bool.lem`
and repeats both kernel proofs. `lem_file` checks the parse and `lem_rfl`
checks acceptance and comparison by kernel conversion. Only the import
facade remains local in this replay. This proves a result for these
specific strings and full predicate quantification. It supplies neither
a correctness theorem for arbitrary parses nor a proof about the emitted
prover text.

#### Combining Standard with another adapter

For a prepared plan `p`, the lower-level checks take
[`Source.Comparison.Setup.standard p`](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Standard/Defs.lean).
To put an adapter `a` first, use `cfg := Setup.combined p a h`,
where `h` identifies its target with `p.rules.target`.
`Setup.combined_hooks` gives exactly `(a.combine p.adapter h).hooks`.

Given `ok : Elaboration.linkFilesWith cfg.rules cfg.prepared.types cfg.hooks fs = .ok d`,
`Examples.Arithmetic.linkedFiles? cfg ok` checks the same two jobs.
`linkedFiles_outputs` proves `Outputs d.world` on success.
The priority check keeps the actual expression hooks and the earlier
adapter, disabling only Standard's relation handler. A regression puts
another relation handler first. It links the same source, but the
comparison declines both targets. Replacing it with a handler that
abstains restores the certificate.

For original texts, use
[`Elaboration.linkSourcesWith_files`](../../../Silmaril/Logic/Lem/Scheduling/Execution/Thms.lean).
It recovers the precise file-link equation with the supplied hooks and
the parse stored in the returned development. Thus if `ok` records a
successful `linkSourcesWith`, pass `Elaboration.linkSourcesWith_files ok`
to `linkedFiles?` and `linkedFiles_outputs`.

An adapter may change unrelated declarations. `AgreesOnRelations`
requires equal installation results for every relation declaration,
including with the actual recursive expression checker. Its `prepend`
theorem preserves this agreement under a common earlier handler.
[`Setup.overOrdered_hooks`](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Standard/Ordered.lean)
identifies the hooks with `(a.combine (Ordered.adapter p arb) h).hooks`.
The HOL4 ordered-list installer handles a value specification, so it
defers to Standard on every relation. The check still tests `a` for
priority on both jobs.

#### All original imports

The [optional replay](../../../tests/lem/IndrelnImports.lean) uses the
pinned compiler's printed module list to load the arithmetic file and
all 28 library dependencies unchanged. It keeps the mathematical
profile, enables the [312 release word widths](lem-words.md), and uses
the [guarded unfoldr adapter](lem-lists.md#opt-in-guarded-unfoldr).
HOL4 also needs an interpretation of the
[arbitrary ordered-list function](lem-collections.md#hol4-arbitrary-ordered-conversion).
Here it returns `[]` for every argument. No ordering law follows.

Ordinary Standard rejects the unrestricted `List_extra.unfoldr`.
The guarded interpretation satisfies its recursion equation on terminating
inputs and returns `[]` off that domain. On a self-loop this choice
[differs from native HOL4](lem-lists.md#native-unfoldr).

```sh
python3 -B tests/lem/indreln.py --guarded hol
python3 -B tests/lem/indreln.py --guarded isabelle
```

Each run checks preparation, the original source link and both final
predicates. Its successful branch has type `PLift (Recovered …)`
for the stated mathematical supplies. Success on all 29 files is an
executable observation. Only the smaller inputs above have closed
kernel proofs of success. No import claim or mathematical operation
is evaluated.

#### Pinned comparison

The [differential test](../../../tests/lem/indreln.py) checks the original
and two edits separately. Adding list modes to the separate blocks gives
a missing-addition-mode error upstream. Combining the blocks with those
modes yields runnable OCaml. The test compares both functions on the
grid from 0 through 9 and checks both structural and scheduled Lean witnesses. A separate Boolean
join compares ordered lists on both inputs with Standard on both targets.
Standard uses just the join declaration and OCaml imports its prelude.
For the asymmetric input the rows are `[false, true, true]`. Both search
paths use source clause order. The pinned converter prepends rules
[on collection][collect-rules] and [again on translation][transform-rules].
Standard option choice agrees with the head of the emitted list. The pin
[infers list modes only][out-modes] and rejects the option version of this join.
With distinct child witness types the pinned converter reports a type
mismatch in this join. Standard checks the source-ordered fields.
These comparisons do not verify the text generators or run HOL4 or Isabelle.

### Other regressions

The [parsed regressions](../../../Silmaril/Logic/Lem/Indreln/Source/Tests.lean)
include `tc`, mutual calls, successive blocks, malformed inputs and every
choice. The [Ott reduction test](../../../Silmaril/Logic/Lem/Indreln/Source/Examples/Tests.lean)
parses the type declarations and relation from [`out10.lem`][out10].
[`Examples.testReduce`](../../../Silmaril/Logic/Lem/Indreln/Source/Examples/Defs.lean)
also accepts that declaration from the complete file. `Examples.testFile`
checks the preceding type groups with the datatype elaborator. The
fixture supplies the string type and interpretations of the term operations.
It executes all
three witness constructors, rejects a false guard and a wrong child tuple,
and checks that the requested pure evaluator fails the coverage criterion.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln +Silmaril.Logic.Lem.Indreln.Examples.Thms
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Indreln +Silmaril.Logic.Lem.Indreln.Examples.Thms'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Indreln.Source.Thms +Silmaril.Logic.Lem.Indreln.Source.Tests +Silmaril.Logic.Lem.Indreln.Source.Examples.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Indreln.Source.Adapter.Tests +Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests +Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Literal'
python3 -B tests/lem/indreln.py
```

[declaration]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1072-L1073
[parser]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L758-L799
[types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1913-L1955
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3448-L3462
[hol-reln]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1277
[isabelle]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1015
[even]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln.lem
[arith]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln2.lem
[tc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_defs.lem
[out10]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/textests/out10.lem
[modes]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L435-L498
[converter]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L312-L358
[witness]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1482-L1799
[choices]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1162-L1265
[result-types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L70-L77
[schedule]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1861-L2036
[collect-rules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L434-L447
[transform-rules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L2036-L2040
[out-modes]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L2077-L2106
