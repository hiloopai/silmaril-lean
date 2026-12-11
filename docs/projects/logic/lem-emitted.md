# Checking an emitted Lem definition or assertion

Use [`Standard.VerifiedTargets.Emitted.Native.Thms`][native] when checking an actual
output of the [standard linker](lem-standard.md) and the pinned Lem compiler.
The unit of verification is a **closed ground instance of a definition
or assertion after native elaboration**. The two readers extract kernel
terms from the generated theories. Lean checks the terms against the
linked source and interprets them using the [native target proofs](lem-verified-targets.md).

## When the compiler changes an operation

Use [`checkExpansion`][expansion] if one symbol map cannot describe
both expressions. Supply a typed Core term and two
`Directives.Inline.Templates` tables. Each table turns a ground
reference of the proposed term into a closed expression of the same
type. For example, one table can select a dictionary field and the
other can apply an imported operation with its arguments permuted.

Lean reads the kernel fields before using the proposal. It checks the
source expansion against the linked body and the output expansion
against the read term. Each comparison allows a pass of head beta
contraction on both expressions, including after source unfolding. A definition cannot
refer to its own emitted name. The original term remains available
through `Expanded.fields`. `Expanded.value` requires agreement on
the template pairs used in the proposal. [`Expanded.ordered`][laws]
derives it from an ordered check, independently justified imports and
the equations for the rows. The proof covers open applications and
lambda bodies under every environment. The readback itself is closed.

There are two lists of obligations. One concerns the template pairs
used by the witness. The other concerns the native operations in the
decoded term. [`Expanded.hol4_mixed`][targets] uses the same names as
the HOL4 mixed reader. `Expanded.hol4` allows other interpretations,
whose association with kernel names must be justified by the caller.
`Expanded.isabelle_claim` takes a representation of the decoded term
in the chosen Isabelle model.

A definition checked this way yields an [ordinary dependency row][echain].
Use `Expanded.mixedStep` for the HOL4 equation with the qualified
left-hand side and original decoded right-hand side. Use
`Expanded.inlineStep` for the Isabelle equation after inlining the
checked equality instance. Both schedule the remaining native operations
even when head beta contraction discards a subterm. In the [curry
client][compose], either row can follow a directly checked library
definition and supply the consumer of `matches`.

### Where the equations come from

| Constructor | Evidence used in place of an assignment to the whole function |
| --- | --- |
| [`Equation.ofUnique`][laws] | Prove the source solves a system of equations and solutions are unique. Check the native equations with parameters computed from earlier rows. |
| [`Equation.namedLaw`, `slotLaw`][steps] | The same reasoning for the HOL4 `Required` and Isabelle `slotAgrees` predicates. These rows can precede `mixedStep` and `inlineStep`. |
| [`Equation.method`][method] | With standard products, projecting a packed dictionary requires only the selected method. The other fields need no native counterparts. |
| [`Equation.comparator`][comparator] | The [HOL4 comparator checker][compread] identifies the public value, selected implementation and qualified generated name. The native equation at the composed type arguments suffices in any larger plan and signature containing the declaration. |
| [`Equation.variant`, `nothing`, `just`, `ordering`][variant] | The [Isabelle variant reader][variants] recovers a constructor and its coordinates from a unique allocated layout. `variant_holds` accepts independent slot evaluation under aligned coordinates, even in a different layout from a later use. |

The [recursive example][rec] uses the existing Standard link of
[pinned `List.listEqualBy`][listcmp] and Boolean conjunction. Four
constructor equations determine the entire higher-order function for
**every** comparator. The recursive candidate is bound in these
equations. Its own value is never an initial import. On Isabelle,
`listStep` needs `andStep` first. On HOL4, `hol4Step` uses ordinary
conjunction. [Kernel tests][rectests] reject the wrong order and a
natural-number instance used for Boolean lists. These are semantic
clause conditions. The tests do not read a recursive definition from
the native kernel. The source uses the original declarations in a
projection.

`selected_iff` shows precisely when it is safe to print a call to
`listEqualBy cmp` as list equality. The selected `cmp` must recognize
element equality. The constant-true method violates this condition.
Recursion alone gives no such law. Partial recursion without a unique
total solution needs a domain restriction before it can supply a row.

### Complete Maybe import chain

The [regression][structural] emits the complete pinned `Bool`,
`Basic_classes`, `Function` and `Maybe` modules with auxiliary level
`auto`. Both kernels prove and return all 54 propositions. On Isabelle
the reader reproves the stored propositions without oracles. On HOL4
it replaces the auxiliary script’s assertion callback and checks the
theorem tags. The
[Lean driver][sdriver] links the same inputs with full predicates,
checks the order of labels and runs the following comparison.

| Module | Emitted assertions per target | Paired expression checks per target |
| --- | ---: | ---: |
| Bool | 22 | 22 |
| Basic_classes | 9 | 9 |
| Function | 0 | 0 |
| Maybe | 23 | 23 |

[`Boolean.result?`][boolcheck] uses independent truth tables.
The Boolean decision trees, including xor printed as negated
equivalence, have proved template laws. A successful check returns
the value with a proof of equality to the linked claim. A refutable
claim can return `some false`. Reversing the operands of the first
xor or substituting bare truth in any of the 22 rows fails. The HOL4
interpretation uses derived connectives in the equality fragment.
`Boolean.hol4_iff` needs standard carriers but no imported constant
equations. `Boolean.isabelle_iff` uses the canonical HOL model of
the independent truth tables.

Add `--kernel-bool` to the replay below to check all 22 actual
readbacks, labels and values in Lean's kernel against the complete
original Bool file, and audit the proof dependencies. This optional
check uses more memory than the executable four-file regression.

[`Order.reader?`][ordercheck] and [`Options.reader?`][optcheck]
recover the unique allocated datatype, public constructors and anonymous
pattern operations through [`Standard.Variant`][stdvariant]. The option
checker also verifies the installed structural comparator. Its source
templates project the selected methods of the packed Boolean and option
dictionaries. The option comparison recognizes equality by injectivity
of the datatype view. This covers the selected prover overrides. It
gives no structural law for an arbitrary user dictionary.

For example, [`Maybe.maybe_3`][maybe3] tests
`maybe true not (Just true) = false`. The HOL4 readback uses
`option_CASE (SOME T) T (λx. ¬x)`. Isabelle puts the scrutinee last
in `case_option True (λx. ¬x) (Some True)`. In both cases the
default is unused. Changing it to false preserves the truth of this
assertion but fails the expression check. The ordering checker likewise
reconstructs both occurrences of a wildcard in the three-way case.
It rejects a change to an unselected branch. Replacing any of the 54
statements with bare truth fails.

### What the three checks establish

1. **Native proofs.** Both provers check the original propositions.
   The replay also proves the [HOL4][hbranches] and [Isabelle][ibranches]
   branch equations at arbitrary Boolean arguments and functions.
   Each prover abstracts the same arguments on both sides and returns
   both closed terms with their types.
   It checks both the generated `ordering_cases` and the datatype
   eliminator. See also the [independent structural proofs][structguide].
2. **Native fields in Lean.** The [kernel test][kvalues] takes only
   the target and the actual field lists. It proves that all 54
   decode and evaluate to true for every carrier with the indicated
   option or ordering bijection. It audits the theorem dependencies.
   The [equation check][nativebranches] independently verifies every
   equation in order against a typed pair of expressions. These
   calculations alone do not check a source key or expression.
3. **Source comparison.** The driver runs the paired checker on all
   54 fields in the unchanged four-file link. The [`ClaimTable`][tables]
   API returns the actual decoded term, a successful lookup at the
   generated header and both expression comparisons. `observed`
   identifies the native value with the linked value, including for
   false claims. `holds_of_batch` transfers the native proof to a
   named claim **if** its expression comparison succeeds. The default
   replay checks the four-file comparison in executable code.

#### All 58 obligations in the kernel

```sh
python3 tests/lem/emitted.py --hol4 /path/to/HOL --isabelle --kernel-maybe
```

This optional replay reuses the [whole-source checks](lem-shallow.md)
for the four pinned files, including the exact parse and a proof of
`Standard.linkSources` with `some Standard.fullPredicates`. It uses
the same ASTs, plan and linked development for the [expression
checks][paired] and the four universally quantified schemas. The
argument and size vectors of the nominal ordering constructors, the
inferred scrutinee under a lambda and the HOL4 token replacements
must all reduce compatibly. [Finite layout comparison][shape] reflects
equality of full datatype groups, including each field of each tag.

`Paired.observations` with `Paired.inspected` gives the selected
operation tables and acceptance of each native field list. Use
[`ClaimTable.accepts_observation`][batchproof] to recover the named
claim and expression certificate. Ordered equality of the qualified
keys and absence of duplicates prevent first-match lookup from
skipping a declaration. [`Paired.discharged` and `Paired.valid`][discharged]
cover all 58 obligations of that exact link, including the four
polymorphic schemas proved independently in Lean. The resulting
institution pins the linked runtime. No native equations or source
claim truths are assumed in these theorems. Transferring that result
to other interpretations requires the operation laws below.

The final step [selects the typed consumer][consumers] for each
proposition using the successful comparisons. In the generated
[HOL4][hbatch] or [Isabelle][ibatch] module, `Paired.bool_sat`,
`order_sat` and `option_sat` conclude target satisfaction for **every**
row of the corresponding batch. They use the equations decoded from
the same prover run. They require neither an expression comparison nor
the truth of the source assertion as an extra hypothesis.
On each profile, **`Paired.joint`** supplies one aligned model for
all three batches, every imported branch equation and all 54
propositions. It has no model or source-truth hypotheses.

The conversion checks Bool, the keys and ordering together, then
checks up to four Maybe propositions per declaration. Lean proves
that the six groups concatenate to the original readback. The
[parse and link](lem-shallow.md#larger-literal-files) alone can use
tens of GiB. In one grouped run, the largest single expression
check used about 90 GiB of resident memory. The default runs one
check at a time. `--jobs N` permits concurrent checks and can
increase peak memory substantially.
Add `--out /tmp/checked` to keep the checked modules and fields in
a new directory. To use the concrete theorems from a downstream
Lean file, import `HOL4Batch` with
`LEAN_PATH=/tmp/checked/hol:/tmp/checked/source lake env lean MyFile.lean`.
For Isabelle use `IsabelleBatch` and `/tmp/checked/isabelle` instead.
Keep only one profile on the search path. Both use the same module
names for their respective literal data and comparisons.

#### Four polymorphic kernel propositions

The pinned compiler emits the four [Maybe lemmas][maybe4] at auxiliary
level `all`. Level `auto` omits them. The `--kernel-maybe` replay
[extracts their original quotations][schema-replay] from a separate
`all` emission of Maybe. It checks that the primary theory is
unchanged up to Isabelle's session qualifiers, then proves the
quotations in the same auxiliary theory as the assertions. This
supplies proof scripts for the selected goals, including HOL4's
unfinished tactic placeholders. It leaves unrelated goals at level
`all` out of scope.

| Source key in Maybe | Line | Independent type parameters | Residual source dictionaries |
| --- | ---: | ---: | ---: |
| `isJustNothing` | 128 | 3 | 0 |
| `fromMaybe` | 146 | 2 | 2 |
| `maybe_map` | 167 | 4 | 2 |
| `maybe_bind` | 187 | 4 | 2 |

The [HOL4][schema-hol] and [Isabelle][schema-isa] readers number
type variables on first occurrence. Isabelle accepts only the
ordinary `HOL.type` sort. The [intrinsically typed Core terms][schema-defs]
retain each qualified symbol, its full instantiated type and every
binder. For example, map on `None` quantifies over functions from
parameter 0 to 1. Map on `Some` independently uses parameters 2
and 3. Passing the two clauses at the same types alone would leave
part of the statement unchecked. HOL4 tests option tags and passes
the scrutinee first to `option_CASE`. Isabelle compares with
`None` and passes the scrutinee last to `case_option`.

Import [`SchemaBatch`][schema-batch] with either profile above.
`Paired.schemaFields` proves ordered equality of the four complete
readbacks with the fields generated from the typed terms.
`schemaKeys` and `schemaLookup` identify the statements of the
unchanged four-file link. `schemaModel_eq` uses uniqueness of its
allocated Maybe group to recover the representation used by
`Paired.joint`. [`Options.Schemas.import_agrees`][schema-laws]
identifies the names, types and values of **every** ground option
import at its specialization, including both equality instances.
`typed_key_injective` shows that the qualified name and instantiated
type determine the full instance in this fragment. Thus `agrees_of_key`
also applies to any other occurrence at the same name and type.
`hol4_overlap` applies the agreement returned by `Paired.joint`
under arbitrary binders. `isabelle_overlap` reads the operation
from the common signature using its single carrier identification.

`Options.Schemas.comparison` compares the quantified bodies by
transporting option constructors, elimination, map and bind along
the carrier bijection. The source comparator denotes equality
independently of the residual dictionaries. Their carriers are
inhabited, so quantifying over these unused inputs preserves truth.
The comparison `Paired.law_iff` applies before using the independent
proof of each source obligation. `law_sat` gives satisfaction by
name and `schemas_sat` covers every row. The [negative checks][schema-tests]
detect tied type parameters and refute a well-typed equation of
different option constructors at every assignment.

These four propositions hold at **every assignment of small pointed
carriers** in the HOL4 specialization family or the Isabelle/HOL
expansion of that interpretation. The 54 ground assertions and
their equations use a single deep model per prover. The four
polymorphic proofs use the existing indexed target models and agree
with the ground operations on the overlap. They do not extend a
single deep signature to all possible types or verify the external
parsers, readers or printer.

### Declarations and equations in the consumer's model

| Native equations | HOL4 | Isabelle/HOL |
| --- | ---: | ---: |
| Boolean identity | 1 | 1 |
| Option elimination, map and bind | 6 | 6 |
| Option tag tests | 4 | 0 |
| Ordering elimination and generated `ordering_cases` | 6 | 6 |
| Total | **17** | **13** |

Isabelle prints the tag tests using equality and negation.
For example, the map equation on a present value compares
`λx f. OPTION_MAP f (SOME x)` with `λx f. SOME (f x)` on HOL4.
The input may be any Boolean function. Together with the equation
on `NONE` these two laws determine the value of `OPTION_MAP` on
the entire aligned option carrier.

1. [`Branch.read?`][branch] checks two closed terms at one type.
   `fields_eq` recovers both complete inputs and `resolved` gives
   the qualified instance of every reference. The tests reject
   a different theory and distinguish a well-typed change to a
   projection on the right. `nativeEquations` identifies the decoded
   list with the [option][optlaws] or [ordering][ordlaws] equations.
2. `Branch.Specifies` expresses a characterization of the operations.
   For each table, `specifies` proves this characterization from the
   exhaustive constructor cases and the earlier dependency schedules.
   It quantifies over **all** interpretations of the ground operations.
3. [`Ground.hol4_equations_iff` and `Ground.isabelle_equations_iff`][deep]
   pull the values back from the target model. Once the initial
   operations agree, joint satisfaction of the equations is
   equivalent to agreement on the entire table. The target model
   and translation stay fixed when interpreting a consumer.

**HOL4.** [`Options.declared`][odecl] and [`Order.declared`][rdecl]
check the type operator, visible qualified constants and the result
of substituting Boolean types into their schemes. Missing declarations
and wrong substitutions fail. `declaredGlobals` uses these constants
at every binder depth. The translation expands the logical
primitives into HOL4's equality fragment and proves their meanings. With standard pointed carriers, supply agreement
at the closed constructor instances and satisfaction of the native
equations in the kernel model. `declared_iff` then compares the
consumer with the source. [`Joint.available`][witness] pins both type operators and
checks the declarations in one signature. `Joint.hol4` supplies
a standard kernel model for **any** such separated library, visible
signature and pair of datatype bijections. The named external
operations of the two batches are disjoint. Shared Boolean primitives
are interpreted by the same derived connectives. The paired theorem
takes both bijections from the original link.

**Isabelle/HOL.** [`ImportsTable.batchDomains`][slots] collects the
binder types for all equations and propositions of a batch.
`name_slot` identifies each ground slot by the qualified name and
type in the readback. `Instances.ofSlots` recovers its actual
denotation through the carrier bijections. The option and ordering
theorems require those bijections, agreement on the constructors and
logical primitives, and Pure validity of the equations in that
model of the HOL judgment rules. The Boolean batch uses only a
representation of its logical primitives. `ImportsTable.isabelle_exists`
provides a standard model with the required slot values and equations.
The signature uses numbered, specialized HOL slots. The theorem
does not identify it with Isabelle's complete polymorphic theory.

### Sharing specialized operations

[`HOL4Batch.realizable_iff`][deep] applies to any indexed family of
batches in one separated library and signature. Each batch proves
its primitive laws in standard models and supplies visible declarations
for its remaining references. A single aligned standard kernel model
exists exactly when references to the same qualified external constant
at the same HOL4 type demand the same value. Include self-comparisons.
For necessity, HOL4 schemes use every parameter, so visibility, name
and type determine the full instance. For sufficiency the construction
chooses any demand for each such instance. Unused instances get
default values. This alone says nothing about their equations.

On Isabelle, [`ImportsTable.Placement`][placements] preserves the
qualified name, scheme, type arguments and term structure.
`Placement.sentence_iff` and `equation_iff` require only agreement
on the batch's imports and a representation of the common table.
For a ground table with injective typed keys,
[`Ground.slots_realizable_iff`][compatibility] gives the exact
criterion for any indexed set of requests, including repeats.
One model and one carrier identification realize the requests iff
equal typed keys demand equal values. `slot_eq_iff` identifies
precisely which occurrences share a slot.

The [Maybe table][joint] places 20 entries in 17 slots. The three
duplicates are Boolean conjunction, negation and equality. The
option instance of `HOL.eq` occupies a different slot. The
[regressions][audits] also rule out assigning both identity and
negation to the same Boolean operation. `Paired.native` uses the
union of the binder types for all three batches. `claimIn` and
`equationIn` compile the checked expressions into that signature.
The existence results concern the observed fragment. They impose
no axioms from the rest of either prover's libraries.

### Joint models and signature reducts

`Paired.jointRooms` uses the original four-file Standard development.
On [HOL4][hbatch], the ordering and option declarations are checked in
two proper sub-signatures. Each rejects the other's imports. One
sorted model satisfies the images of all 17 branch equations in the
larger visible room. On [Isabelle/HOL][ibatch], the shared table has
an exact model expansion along **any** positional extension, preserving
all 13 equations. In both cases the 54 mapped propositions agree
with their mapped source assertions in every admitted extension of
the pinned link, including the link itself. The claims are conclusions.
The [whole-source replay](#all-58-obligations-in-the-kernel) checks both
theorems and their transitive axiom dependencies.

For separate libraries, decide first whether to preserve just the
observed operations or the entire local models. The latter also
preserves arbitrary assignments made outside the observations.

| What must extend | Exact test |
| --- | --- |
| HOL4 declarations over a fixed operator signature | [`Joint.hol4_signature_iff`][reducts] requires the same scheme wherever a qualified name is declared twice. |
| HOL4 ground imports in those rooms | [`HOL4Batch.joint_iff`][deep] requires pairwise `Compatible`, including self-comparisons, and one standard interpretation of the type families. The source tables and library mappings may differ. |
| HOL4 type families for separated libraries | [`joint_standard_iff`][families] compares the **pointed** operators at every shared nominal name and all arguments. `realizeAt` keeps a specified common interpretation. |
| Isabelle ground imports placed in an injectively keyed common table | [`Joint.isabelle_placements_iff`][reducts] tests the values at repeated qualified ground keys in the original batches. The witness uses one source type interpretation and one set of carrier bijections in the reduct. |
| Exact local models at a specified type interpretation | [`Joint.core_reducts_iff`, `hol4_reducts_iff`, `isabelle_reducts_iff`][reducts] require that interpretation in each reduct and equal functions on every identified declaration. The test covers all assignments, including unused ones. |

For [complete Lem histories][reducts], `Joint.linked_reducts_iff`
takes actual development embeddings and admitted local models. Search
only over the combined primitive inputs. Reconstruct the combined
definitions with `restore`, check admission, and compare the local
**input** reducts. Uniqueness of reconstruction in each local link
then gives the full reduct equalities. This allows an old input to map
to a defined symbol. For pinned links, `Standard.linkAfter_continues`
supplies an embedding after a successful continuation. Unrelated
preparations need their own maps and compatible carriers. Matching
source spellings alone does not supply them.

The [transfer lemmas][transfer] use the existing room satisfaction
conditions. `Placement.agrees_iff` and `Ground.hol4_equations_iff`
let a client derive agreement from the base interpretations and
checked branch equations. Apply `ClaimTable.isabelle_joint_iff` or
`hol4_joint_iff` to a successful observation. For an indexed
specialization, `Branch.specialization_iff` compares two closed
[client programs][client-programs], including saved bodies. It uses
their result bijection, so the source and specialized types can differ.
This comparison does not identify distinct carriers as equal.

**Numbering matters.** Bool uses slot zero for unary negation,
Basic_classes for binary conjunction. The [tests][joint-tests] prove
that no Isabelle prefix signature extends both original layouts.
Use placements to recompile them first. With the same atom numbering
and a prefix of mapped references, [`Binding.sign_le`][model-prefix]
and `Placement.model_reduct` instead preserve the original room
and all its sentences. The tests exhibit such a reduct for Bool,
coalesce `HOL.eq` on Booleans across Bool and Maybe, keep equality on
Boolean options separate, and reject a contradictory Boolean equality.
On HOL4, swapping the coordinates of `NONE` and `SOME false`
obstructs alignment at `option$NONE`. Even a changed default point
can obstruct a common standard type family.

These are object-level existence and satisfaction results. Extra
target axioms, equations at unobserved specializations and equivalence
of the full prover libraries require separate proofs. No categorical
pushout, uniqueness outside the covered declarations or correctness of
the external printer is assumed or concluded.

### Using just the operations in one expression

`Subject.resolved` proves that every decoded reference, even under a
binder, is the unique match at its qualified name and ground type.
`Equation.check_read` restricts a table-wide schedule to these actual
uses. [`Equation.byCases`][ctors] determines a higher-order function by
its values on the aligned constructors. An injective rearrangement of
arguments exposes the scrutinee. Exhaustiveness and the earlier
constructor rows justify the step. [Option][opsteps] and
[ordering][ordsteps] provide `base`, `steps` and a checked `schedule`
for each profile.

- [`Options.hol4_iff`][ohol] and [`Order.hol4_iff`][rhol] compare kernel
  satisfaction with the named source assertion. They use standard
  carriers, aligned constructors and the branch equations for the
  selected HOL4 terms under arbitrary binders. The equality fragment
  implements both equality instances, identity, negation and conjunction
  where used. The caller selects the remaining qualified constants as
  the translation `g`. The semantic hypotheses do not certify that
  an arbitrary `g` uses the right names.
- `ClaimTable.isabelle_ordered_iff` transfers a representation of the
  decoded slots using the same schedules. Supply agreement on `base`
  and the equations in `steps`. `Instances.representation` also
  supports an interpretation at just the observed instances, with
  carrier conversions and slot evaluations. `ClaimTable.isabelle_iff`
  and `canonical_hol4_iff` give unconditional comparisons **for an
  accepted observation** in the canonical models. These allocate
  occurrence slots or fresh names.

Use `ClaimTable.hol4_slice_iff` or `ClaimTable.isabelle_slice_iff`
to limit the required laws to one readback. On Isabelle, `Instances.Slots`
identifies the observed slots through the carrier conversions. The
candidate need only interpret ground instances. For `Maybe.maybe_3`
the [kernel test][kvalues] finds exactly **one** equation row on each
target, the corresponding option eliminator. It requires the two
constructor interpretations, Boolean equality and negation. The
HOL4 equality fragment supplies the last two. There is no assumption
about option equality, tag tests, map, bind or identity in this slice.

The ML readback and the association of imported names with external
implementations remain part of the replay. Native proofs of the
equations do not assert them in every deep model. The three batches
use Boolean payloads. The shared model satisfies their observed
instances. Auxiliary level `auto` omits the four polymorphic
schemas. The model theorem leaves the other instances and the rest
of the emitted theories unspecified.

## Checking a chain of definitions

The [three-file client][curry] imports the original polymorphic
[`Function.curry`][function] and [structural equality][basic].
The two library projections also keep the module renames on line 7.
Unlike the list example below, they omit the intervening lines.
The replay checks the projection bytes. The only foreign term site
is `Basic_classes.unsafe_structural_equality`. Both links enable
`some fullPredicates` and leave the optional real operations off.

```lem
open import Basic_classes Function
val matches : bool -> bool -> bool
let matches = Function.curry (fun p -> unsafe_structural_equality p (true, false))
assert different : matches true false
```

| Native name | HOL4 | Isabelle/HOL |
| --- | --- | --- |
| Library definition | `lem_function$curry` | `Lem_function.curry` |
| Anonymous pair | `pair$,` | `Product_Type.Pair` |
| Structural equality | `min$=` | `HOL.eq` |
| Client definition | `client$matches` | `Client.matches` |

The kernels specialize `curry f = (λa b. f (a,b))` twice and prove the
closed equations with `f` abstracted. [Lean checks][csource] both
substitutions, `[bool, bool, bool]` and `[bool, list bool, nat]`.
The client uses the first. The second has three distinct parameter
types and cannot be certified with the first readback.

1. Pair construction suffices to check the library RHS. Its equation
   supplies the value of `curry` for the next definition.
2. The client needs that library instance and pairing. Native equality
   compares two Boolean pairs under a lambda. Standard has already
   expanded this comparison into quantification over predicates in
   the saved body. With `expand := true`, Lean unfolds the comparator
   on the readback side for comparison, keeping `Function.curry`
   opaque. Native evaluation still uses the original decoded term.
3. The equation for `matches` then discharges the only constant in the
   assertion. [`hol4_claim` and `isabelle_claim`][chain] prove the
   result. The source [`matches_iff`][csource] characterizes every
   input. The assertion contributes no premise.

The [dependency check][ordered] accepts the two equations used by the
assertion. It also accepts the batch with **both** instances of
`curry`. It fails if `matches` comes first, or if the only library
equation is for `[bool, list bool, nat]`. Both pair constructors
are available in the latter test. [`hol4_equations` and
`isabelle_equations`][chain] give a joint interpretation of all
three equations on each target.

Reversing the equality operands in the generated client still lets both
kernels prove the assertion. Lean rejects the changed RHS. It also
rejects a well-typed swap of the pair coordinates and a self-reference.
Success proves agreement. Failure can mean a different but equivalent
expression.

## What changed when we swapped two arguments?

The [example][fixture] links a client and lines 14 and 34–40 of
[`library/list.lem`][list]. Padding in the projected file preserves the
original positions of those lines. The rest of the library, including its
dependency imports, is omitted. The client defines
`addbits = fun a b xs -> a :: (b :: xs)` on Boolean lists. It also
defines `keepbit = fun x y -> x` and asserts `keepbit true false`.

| Profile | Selected foreign job for `List.::` | Definition in the native kernel | Constructor |
| --- | --- | --- | --- |
| HOL4 | `::`, line 37, bytes [1488, 1542) | `client$addbits_h` | `list$CONS` |
| Isabelle/HOL | `#`, line 39, bytes [1598, 1651) | `Client.addbits_i` | `List.list.Cons` |

[`Lists.located` and `occurrence`][source] check both original lexical
sites, including the columns and zero-based declaration indices in the
projected block. [`Build.install_site`][site] connects the saved block and
its remaining suffix to an input file. The replay compares the selected
bytes and offsets to the upstream checkout.

| Input to the stock prover | HOL4 | Isabelle/HOL |
| --- | --- | --- |
| Original infix client | Accepts. Lean validates both definitions and the claim. | Same. |
| Reverse just the two heads in the emitted file | Well typed. Lean rejects it. | Same. |
| Write `List.cons a (List.cons b xs)` in the client | The emitted prefix `(::)` is free in this theory. Definition rejected. | Prefix `(#)` resolves to the original term. |

Both kernels prove the result on `true`, `false` and the empty tail.
Swapping the heads changes the result to `[false, true]` while keeping
every name and type. Lean's `swap_rejected` checks that the altered
readback passes the type checker and fails source comparison.
The prefix replay compares the alternative output against the original
infix certificate. The Lean source theorem concerns the infix client.

## How to check another expression

1. Link for the selected target. Use `Subject.specialize` with a public
   value at the declared scheme, a definition job for its canonical
   key and a full substitution into ground types. `Subject.definition`
   handles arity zero. Use `Subject.claim` for a named assertion. The header
   uses [`Output.ofBuild`][output] on the final build. It checks the
   target, definition versus claim, theory and name. This profile uses
   flat paths, ordinary renames and the auxiliary theory for assertions.
2. Extract the resolved kernel term. The [HOL4][holml] and [Isabelle][isaml]
   examples walk typed terms and reject free or schematic variables.
   After the header, write the type and expression in prefix order.
   Type tags are `bool`, `nat`, `list`, `prod`, `arr`, `option` and
   `ordering`. The last two require the exact Lem nominal heads
   `Maybe.maybe` and `Basic_classes.ordering` and the corresponding
   qualified native operators. Expression
   tags are `true`, `false`, `bound i`, `const theory name type`,
   `abs type body` and `app function argument`. Binder zero is
   innermost. Qualified operators determine the type tags.
3. Supply one table entry for each needed qualified constant at each
   result monotype, including its full source type substitution.
   [`Subject.decode`][reader] reads the fields independently of the
   expected expression. `Core.Linked.check` checks application domains
   and the whole result type. Missing or ambiguous entries, out-of-scope
   binders, a different header and trailing fields fail.
4. [`validateSymbols`][check] compares the result with the unfolded
   source using the world's symbol test, including anonymous basis
   symbols. Choose which earlier equations to retain. Leave `expand`
   off for a direct syntax check. Turn it on to unfold unretained
   definitions and contract head beta redexes on the readback side too.
   The subject's own key cannot be retained on the source side or
   unfolded on the readback side. Calls to the emitted name of the
   definition being checked are rejected. Symbols remaining in the
   comparison must match at every type argument, including phantom ones.
   The original `validate` uses a certified reverse key lookup and
   requires a name at every occurrence. For that mode start with
   `retainSites d.foreignSites` and `b.files.extension.trackKeys`.
5. Use the returned `Checked` certificate. `decoded` records successful
   reading, `unique` rules out a second result and `fields` reconstructs
   the exact header, type and ordered body fields. `compared` gives typed
   structural equality after removing routes and applying the chosen
   comparison. In direct mode, `source` rewrites the mapped term
   itself. Supply model equations for the original readback.

## Discharging dependencies in a batch

Use [`Equation.check`][rows] for an ordered list of ground definitions.
Each row contains the declared instance, the references it
uses and a proposition stating its native equation. The constructors
prove the local equivalence from the checked body.

| Target | Construct a row | Identity test | Final references to check |
| --- | --- | --- | --- |
| HOL4 | `Checked.mixedStep` | `mixedSymbolEq` | `Lem.ToHOL.refs c.term` |
| Isabelle/HOL | `Checked.inlineStep` | `b.world.symbolEq` | `(Inline.binding b.world.symbolEq e.val A c.term).refs` |

Start with the primitive instances whose laws have independent proofs.
For each row, the checker looks for every dependency among those imports
and earlier results. Only then does it add the declared instance.
Finally it checks the references of the expression or assertion.
`Directives.Linker.sameRef` tests the symbol, scheme and entire
substitution. A symbol with an inconclusive identity test may be rejected.

Given success and agreement at the initial imports, [`Equation.holds_iff`][batch]
shows that all the native equations hold exactly when all declared and
requested instances agree. Apply `Equation.discharge` to proofs of those
equations. The resulting obligations feed `Mapping.onUses_iff` on HOL4
or `transferSlots` on Isabelle. The [assertion proofs][chain] do this
for the actual decoded claim. A successful dependency check alone does
not prove any equation. An instance listed as an initial import still
requires independent evidence, even if a later row defines it.

[`Equation.slice`][rows] walks a schedule backwards from the required
instances. It selects the last matching row, replaces all occurrences
that row supplies with its dependencies and continues through earlier
rows. It returns the remaining imports and the selected rows in
dependency order. Repeated imports are allowed. [`slice_iff`][batch]
characterizes success on the selected rows by coverage of the remaining
imports. `check_slice` shows that after a successful check both lists
are subsets of the originals and the new schedule passes. Apply
`discharge` to that check. The [recursive test][rectests] drops the
unused natural-number instance but keeps Boolean conjunction. Moving
conjunction after the recursive equation leaves it as an import. The
procedure does not search for the shortest possible proof.

## What the kernel proves

[`Checked.mappedValue`][api] applies in **any admitted source model**
in either comparison mode. The native replacement theorems below
use the designated runtime and its installation laws. Supply
`(Development.adaptedModel b).property` for runtime admission.

- [HOL4][mixed] uses `mixedTable` and `Basic.Lowering.forget`.
  [`imports_eq_mixedTable`][names] identifies the table from the
  [HOL4 assertion reader][hreader] with `mixedTable` at its resolved
  instances. Both use the same qualified kernel names.
  `Checked.hol4_mixed` interprets the decoded expression in standard
  pointed carriers. The HOL4 term for `min$=` is the function
  `λx y. x = y`. `Required` checks named imports at the composed
  substitution, structural equality by its source realization law,
  and pairs by the ordinary coordinate law. Abstract projection laws
  alone do not identify the coordinates of a pair value.
  `mixed_local_iff` exchanges a typed `mixedEquation` in the same
  model for the corresponding named obligation. `hol4_mixed_claim`
  compares kernel satisfaction with the linked assertion.
  `mixed_model` realizes all these obligations jointly given separated
  type names, a world with rules and the structural equality law.
  [`Curry.hol4_witness`][chain] supplies the signature and model.
- [Isabelle][inlined] uses the identity map. `equalityAt?` checks
  the installation, symbol and `HOL.eq` spelling at one chosen
  instance. `Checked.isabelle_inline` and `isabelle_inline_claim`
  use the native comparator. Other occurrences require slots.
  `inlineEquation` looks up the exact declared reference by header
  and monotype and compares its encoded value with the inlined RHS.
  `inline_local_iff` discharges that reference once the residual
  slots agree. `transferSlots` carries these checks into the next
  layout. The [example][cisa] shares one independent interpretation
  of currying, pairing and `a && !b` across the layouts. It proves
  both equations and supplies all remaining slots.

For ordinary named imports the [original API][api] also works with
other admitted source models.

- `Checked.hol4` compares the native denotation with the source value
  under standard pointed carriers and `Mapping.Compatible`. Use
  `hol4Table`, `Mapping.forget` and direct comparison.
  `compatible_iff` limits the checks to actual occurrences.
  `hol4_local_iff` handles a later use of a monomorphic definition.
  The source key and emitted theory/constant must match. Given agreement
  on the earlier body, the defining equation in the same target model
  is equivalent to agreement at the later occurrence.
- `Checked.isabelle` compares the decoded HOL term with the encoded
  source value. `isabelle_claim` gives an iff for Pure validity in a
  model of the HOL judgment rules. `ofImports` builds the required
  representation from ground carrier bijections, a single operation
  per qualified name and type, and checks linking its value to each
  target slot. Use `VerifiedTargets.slot_iff` for deep slot equations.

In the [HOL4 example][hol], the only imported operation for the list
function is Boolean `CONS`. An equation with the decoded `keepbit` RHS
discharges the entire claim. With the two declared schemes and separated
type names, `hol4_model` supplies a joint model. The [Isabelle example][isa]
independently interprets the two used schemes by list construction and
first projection. It checks the projection against the earlier RHS.
Both list theorems apply to all heads and tails. No assertion is installed
as a source axiom.

## Reproduction and trust boundary

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Standard +Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Audits +Silmaril.Logic.Lem.Directives.Linker.Output.Tests'
python3 tests/lem/emitted.py --hol4 /path/to/HOL --isabelle
```

The first command needs only the repository toolchain. The
[optional replay][run] builds [Lem][list] using OCaml, ocamlbuild and
ocamlfind, checks the [HOL4 revision][holpin] and [Isabelle2026][isapin]
on `PATH`, and prints SHA-256 hashes of the generated files. Each flag
can be used separately. An optional positional argument specifies a local
Lem repository from which to fetch the same pin. For a partial HOL4
build, run `../../bin/Holmake ternaryComparisonsTheory.uo` in
`HOL/src/sort` first.

The replay loads the emitted definitions and checks the resulting
theorems. HOL4 replaces the auxiliary testing helper with a kernel proof
of the unchanged assertion quotation. Isabelle's generated proof of
`keep` uses the normalization oracle here. The replay independently
reproves the stored proposition by simplification, checks the conclusion
and audits the new proof for oracles and hypotheses. The original
Isabelle theories are unchanged.

The replay also generates and loads the complete pinned `Bool`,
`Basic_classes` and `Function` libraries, with auxiliary output enabled
only for the client. The Isabelle imports use the replay's
`LemEmitted` session. All four native observations must match the
fields of the projected example. The [full-link test][full] runs
`Standard.linkSources` on these entire files and the client, checks
the definition jobs, equality installation and foreign site, and runs
`validateSymbols` on those same observations. It also checks rejection
of the wrong specialization and reversed comparison. The [test
predicate supply][logical] is provably equal to `fullPredicates` and
has no external evaluator. The checker needs syntax only.

The Lean theorem begins at the fields. Native parsing, kernel access,
the ML readers and the external byte comparison are outside that proof.
A fabricated readback alone gives no evidence about a file. The replay
compares the actual readback with the kernel-checked fields. It also
runs the executable validator on the list readback. The concrete Lean
model and equation proofs for `curry` use the projected sources.
The complete library link is an executable regression. Use the replay
only on trusted scripts, since native
theories can execute ML. This check covers individual observations.
It does not establish correctness of Lem's printer, arbitrary imported
theories or all output declarations. The specialization checks cover
individual substitutions. The [HOL4][closehol] and [Isabelle][closeisa]
readers close the single argument of `curry` by kernel inference.
General left-hand patterns, uninstantiated schematic types, other nominal type
operators and other changes of shape need further rules. Additional
library axioms and partial operations still require their own model
conditions.

[api]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Thms.lean
[native]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Thms.lean
[mixed]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/HOL4.lean
[inlined]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Isabelle.lean
[curry]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Defs.lean
[csource]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Source.lean
[chain]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Thms.lean
[ordered]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Chain.lean
[rows]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Chain/Defs.lean
[batch]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Chain/Thms.lean
[names]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Defs.lean
[hreader]: ../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback.lean
[cisa]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Isabelle.lean
[closehol]: ../../../tests/lem/emitted/curry.sml
[closeisa]: ../../../tests/lem/emitted/ObserveCurry.thy
[function]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L74-L75
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L60
[reader]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Defs.lean
[check]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Check.lean
[output]: ../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean
[site]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[fixture]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Defs.lean
[source]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Source.lean
[hol]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Thms.lean
[isa]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Isabelle.lean
[holml]: ../../../tests/lem/emitted/observe.sml
[isaml]: ../../../tests/lem/emitted/Readback.ML
[run]: ../../../tests/lem/emitted.py
[full]: ../../../tests/lem/emitted/Full.lean
[logical]: ../../../tests/lem/library/numbers/Logical.lean
[list]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L14-L40
[holpin]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[isapin]: https://isabelle.in.tum.de/repos/isabelle/rev/096842708b28
[expansion]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Targets.lean
[steps]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Steps.lean
[method]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Dictionary.lean
[comparator]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Comparator.lean
[variant]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Variant.lean
[rec]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Comparison/Thms.lean
[rectests]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Comparison/Tests.lean
[boolcheck]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Boolean/Thms.lean
[compread]: ../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Comparator/Thms.lean
[variants]: ../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Thms.lean
[listcmp]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L86-L105
[structural]: ../../../tests/lem/emitted_structural.py
[sdriver]: ../../../tests/lem/emitted/Structural.lean
[structguide]: lem-structural.md
[echain]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Chain.lean
[compose]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Curry/Composition.lean
[ordercheck]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Order/Thms.lean
[optcheck]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Thms.lean
[stdvariant]: ../../../Silmaril/Logic/Lem/Standard/Variant/Thms.lean
[maybe3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L83-L96
[tables]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Claims.lean
[ctors]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Constructors.lean
[opsteps]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Equations.lean
[ordsteps]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Order/Equations.lean
[ohol]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/HOL4.lean
[rhol]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Order/HOL4.lean
[kvalues]: ../../../tests/lem/emitted/NativeValues.lean
[hbranches]: ../../../tests/lem/emitted/branches.sml
[ibranches]: ../../../tests/lem/emitted/Branches.thy
[shape]: ../../../Silmaril/Logic/Lem/Datatype/Shape/Thms.lean
[batchproof]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Batch.lean
[paired]: ../../../tests/lem/emitted/Compared.lean
[discharged]: ../../../tests/lem/emitted/Discharged.lean
[nativebranches]: ../../../tests/lem/emitted/NativeBranches.lean
[consumers]: ../../../tests/lem/emitted/Consumers.lean
[hbatch]: ../../../tests/lem/emitted/HOL4Batch.lean
[ibatch]: ../../../tests/lem/emitted/IsabelleBatch.lean
[branch]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Branches/Defs.lean
[optlaws]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Branches/Defs.lean
[ordlaws]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Order/Branches/Defs.lean
[deep]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Branches/Thms.lean
[odecl]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Branches/HOL4.lean
[rdecl]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Order/Branches/HOL4.lean
[slots]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Branches/Isabelle.lean
[witness]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Branches/Examples.lean
[placements]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Defs.lean
[compatibility]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Thms.lean
[reducts]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Reducts.lean
[transfer]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Transfer.lean
[joint-tests]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Tests.lean
[model-prefix]: ../../../Silmaril/Logic/Lem/ToHOL/Model/Thms.lean
[families]: ../../../Silmaril/Logic/HOL4/FromLem/Assertion/Thms.lean
[client-programs]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Saved.lean
[joint]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Joint/Maybe.lean
[audits]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Audits.lean
[maybe4]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L128-L190
[schema-replay]: ../../../tests/lem/emitted_schemas.py
[schema-hol]: ../../../tests/lem/emitted/schema.sml
[schema-isa]: ../../../tests/lem/emitted/Schema.ML
[schema-defs]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Schemas/Defs.lean
[schema-laws]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Schemas/Thms.lean
[schema-batch]: ../../../tests/lem/emitted/SchemaBatch.lean
[schema-tests]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Options/Schemas/Tests.lean
