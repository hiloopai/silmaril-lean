# HOL4 as a target for Lem

Import [`Silmaril.Logic.HOL4`](../../../Silmaril/Logic/HOL4.lean) for a resolved,
typed fragment of HOL4. [The Lem adapter](#from-linked-lem-to-hol4) translates
linked terms and transfers consequences back to the Lem institution. The [example](../../../Silmaril/Logic/HOL4/Examples.lean)
follows Lem's `Function.flip` through its `combin$C` target representation to
a local HOL4 definition. It proves the argument-order law in two rooms and
constructs a model satisfying both defining equations.

For [original source files](lem-language.md#from-a-source-derivation-to-the-three-target-rooms),
`Development.targets` at `.hol4 V` identifies the ordered claims
of a realized history for any naming supply `V`. The independent
source typing rules also admit files without a total HOL model.
`Emission.equation_iff` checks an open equation in a particular
target model using the laws of its lexical reduct.

The [institutional translation](#composing-the-lem-and-hol4-institutions)
concerns containment in a family of mathematical models. Each component
has a finite vocabulary. Components share one interpretation across
pointed type assignments. To borrow a consequence, the relevant source
models must have expansions satisfying the target premises together.
For a checked link, the [joint translation](#one-hol4-signature-for-a-checked-history)
also realizes the ordinary defining equations and claims retained in
its rows in a single polymorphic HOL4 model. [Length-polymorphic
sources](#lexical-claims-and-definitions-at-arbitrary-lengths) use
the family translation at each admitted assignment.
The [native replays](#replaying-the-indexed-and-ground-examples) check
particular emitted declarations and theorem statements in pinned HOL4.
They cannot establish that coverage or certify the printer.

```sh
lake build --wfail Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.Examples
```

## What the target records

The reference implementation is the **standard HOL4 kernel** at
[`b92a6db59ff2b41870fb3481adec0323bdb8803f`][hol]. Its theory-qualified
identities, ancestry lookup and constant type matching determine the input
boundary. [Silmaril's sorted HOL](../logic-hol.md) supplies the proof kernel,
type judgments, environments, pointed carriers, equality and selection.
The HOL Light institution elsewhere in the library concerns a separate calculus.

| HOL4 source | Lean representation |
| --- | --- |
| [`Type.mk_thy_type`][types] | `QName` is a pair of strings. `Fam O n k` has `n` schematic parameters and still needs `k` arguments. An external operator carries a lookup proof. Argument and term types must be saturated. `min$bool`, `min$fun` and `min$ind` have dedicated constructors. |
| [`Term.mk_thy_const`][terms] | A signature returns one scheme per qualified key. An `Instance` supplies a simultaneous substitution. `Term.const` requires the visible scheme and has the resulting type. Two visible instances with the same key and type are equal by `Instance.eq_of_key_type`. |
| [`KernelTypes.term`][kernel], [`mk_abs`][bind] | `Var.here` and `Var.there` resolve to de Bruijn indices. Open variables occupy explicit context slots. Substitution changes types without merging slots. Application requires identical domain and argument types. |
| [`min` constants][min], [`boolTheory`][bool] | Boolean literals, saturated equality and selection, and universal quantification via equality with the constant-true function. `Term.denote_all_iff` gives the Lean universal property. |
| [`Theory.new_definition`][theory], [`Thm.gen_prim_specification`][spec] | A `Definition` requires a fresh external key, a closed body typed in the old signature and a scheme whose type mentions every parameter. This last condition excludes hidden type variables in the body. |

See the [syntax](../../../Silmaril/Logic/HOL4/Syntax/Defs.lean) and
[instantiation and lowering](../../../Silmaril/Logic/HOL4/Syntax/Thms.lean).
Names stay paired throughout lowering. `local$C` and `combin$C` can coexist.
Bare-name selection, overloaded printing, type synonyms and validating the
ancestry supplied to the translation remain linker responsibilities. This
profile seals `min` and reserves `bool$T`, `bool$F` and `bool$!`. It assumes
a stable snapshot without deletion, redeclaration or stale kernel identifiers.

## Shallow definitions and their guarantees

```lean
import Silmaril.Logic.HOL4.Examples

open Silmaril.Logic.HOL4
variable {O : TypeOps}

def turn : Definition (Signature.empty O) :=
  hol4_def%["demo"$"turn" : Examples.flipScheme := fun f x y => f y x]

hol4_native turnLean for (turn (O := O)) := fun _ _ f x y => f y x with rfl
```

The [quotation](../../../Silmaril/Logic/HOL4/Notation.lean) `hol4%[...]` supports
application, nearest-binder lookup, `fun`, `∀`, `∃`, equality, `∧`, `→` and
`[term]` splices. For an open term use `hol4%[a f h ⊢ ...]` to name the
existing slots in binder order, nearest last. [Derived connectives](../../../Silmaril/Logic/HOL4/Connectives.lean)
use HOL4's [existence by selection][bool] and an equality encoding of
conjunction and implication. Their truth conditions hold in every model.
The encoding makes no reference to a primitive implication constant.
The expected type or surrounding applications determine binder types.
`hol4_def%` checks concrete names and freshness. `hol4_native` introduces an
ordinary Lean definition and an `agrees` theorem. Its final argument must
prove equality with the interpretation of the body for all parent models and
ground substitutions. `Definition.eval_native` uses that proof and satisfaction
of the defining equation to evaluate the lowered reference at the native value.

- [`Term.eval_lower_iff`](../../../Silmaril/Logic/HOL4/Thms.lean) equates sorted
  `HOL.Eval` with the recursive Lean interpretation for every ground typed term,
  kernel model and environment. `Term.lower.typing` supplies `HOL.HasType`.
  Use `Term.subst` to specialize a schematic term first.
- [`institution O`](../../../Silmaril/Logic/HOL4/Theory/Thms.lean) varies the
  visible constant declarations by inclusion with type operators `O` fixed.
  Sentences are closed ground Boolean terms. Models form a discrete category.
  `comparison` makes lowering natural along inclusions. `kernelCorridor`
  restricts ambient interpretations to the visible instances. Every model
  expands by assigning defaults to invisible symbols. Hence `entails_lower_iff`
  preserves and reflects semantic consequence. `proves_sound` transfers
  a sorted `HOL.Proves` certificate with its entire hypothesis list.
- [`Definition.presentation`](../../../Silmaril/Logic/HOL4/Definition/Defs.lean)
  translates the parent assertions and adds the defining equation at every
  ground instance. [`expand_models`, `reduct_expand` and `expand_reduct`](../../../Silmaril/Logic/HOL4/Definition/Thms.lean)
  give existence and uniqueness of expansion. `conservative` proves that
  the extended presentation entails a translated old sentence exactly when
  the parent presentation entails it. This is semantic conservativity.
- For **independent** definitions, import
  [`Definition.Parallel.Thms`](../../../Silmaril/Logic/HOL4/Definition/Parallel/Thms.lean).
  All bodies must use the same parent signature and the new qualified keys
  must be distinct. `parallel_models` extends any parent model to one
  ambient kernel model whose restriction to each child is its canonical
  expansion. `parallel_conservative` preserves and reflects parent
  consequence after lowering and adding every instance of every equation.
  [Two Boolean flags](../../../Silmaril/Logic/HOL4/Definition/Parallel/Tests.lean)
  can share a basename in separate theories. Assigning opposite values
  to the same fresh qualified key makes the equations inconsistent.

The [model](../../../Silmaril/Logic/HOL4/Defs.lean) uses small pointed Lean types,
full function spaces, a classical equality test at every type and the repository's Hilbert
choice. Individuals are interpreted by `Nat`. The target vocabulary excludes
predicate subtypes. Polymorphic assertions range over syntactic ground instances.
Primitive interpretations can distinguish different instance types even if
their carriers agree. There is no parametricity premise or theorem.

## Ground type definitions

HOL4's [type introduction rule][tyrule] requires a theorem of nonemptiness
with no hypotheses and a closed predicate. It returns an existential
representation theorem. [The derived bijection rule][bij] names two
functions satisfying inverse and image laws. The Lean
[`TypeDefinition`](../../../Silmaril/Logic/HOL4/TypeDefinition/Defs.lean)
models the ground case of these two steps together.

The type table `O` already reserves a nullary slot for the new name.
Every parent scheme must avoid this slot. `TypeDefinition.check` checks
the slot, predicate and two distinct fresh constant names. For concrete
inputs, `hol4_type%["one"$"one", "rep_one", "abs_one" using old := yes]`
builds a checked proposal. To apply the rule, also prove `Admissible E`.
For example, `admissible_of_witness` accepts a closed term whose membership
follows from the parent assumptions. A proof with no hypotheses suffices
for the empty theory.

The [semantic results](../../../Silmaril/Logic/HOL4/TypeDefinition/Thms.lean)
give the following guarantees.

- In any model of the two equations, `REP` is injective and its image
  equals the predicate. `ABS` is its left inverse.
- `expands_iff` gives existence exactly when the subset is nonempty.
  The construction installs the subset as the carrier, projects values
  with `REP`, and uses a witness for `ABS` outside the subset. The
  equations leave that last choice open.
- `conservative` preserves and reflects consequence when the assumptions
  and conclusion avoid the new type and admissibility holds.
  `conservative_lower` gives the same result in the sorted HOL room.
  [Old-term preservation](../../../Silmaril/Logic/HOL4/TypeDefinition/Old/Thms.lean)
  covers choice, binders and whole instantiated constant types. Only old
  instances are held fixed. An old polymorphic symbol at the new type
  requires separate evidence for any laws to be imposed there.

The [regression](../../../Silmaril/Logic/HOL4/TypeDefinition/Examples.lean)
uses the Boolean identity predicate and choice-defined inhabitant of
[HOL4's `one`][one]. It proves that every value equals the inhabitant and
constructs a model of the equations. The two representation names here
are private, since the upstream proof uses the existential theorem directly.
The checker rejects duplicate names and a predicate mentioning the reserved
type. The empty subset has no model of the equations.

```sh
lake build --wfail Silmaril.Logic.HOL4.TypeDefinition.Examples
```

## From linked Lem to HOL4

Import [`Silmaril.Logic.HOL4.FromLem`](../../../Silmaril/Logic/HOL4/FromLem.lean)
for the translation from the [total Lem core](lem-core.md). The
[client examples](../../../Silmaril/Logic/HOL4/FromLem/Examples.lean) check
both sides of the backend example, reject an ill-typed body, distinguish
two vector sizes and transfer two kernel certificates for polymorphic assertions.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem Silmaril.Logic.HOL4.FromLem.Examples
```

The [linker interface](../../../Silmaril/Logic/HOL4/FromLem/Defs.lean) takes
declaration identities and type arguments after overload resolution.

1. Supply a `Library` for the type operators. [Lem's natural number
   mapping][nat] uses [`num$num`][num]. The other nonprimitive operators
   are [`list$list`][list] and [`pair$prod`][pair]. For a nominal type,
   the key includes the entire resolved constructor and the numeric arguments
   evaluated to naturals. Supply one qualified operator of the right arity
   for each such key. `ty` applies the type arguments in declaration order.
2. Supply a `Link` from each resolved global to a visible qualified constant
   with the translated scheme. The order of parameters must agree and every
   parameter must occur in the scheme type. `translate` maps local variables
   to typed slots and pushes a slot under each lambda.
3. For a fresh external name, pass an intrinsic body to `definition`, or a
   linked body and expected scheme to `definition?`. Given the declaration
   checks, the latter succeeds exactly when the Lem typing judgment holds.
   In the worked example, `swap_checked` returns the same HOL4 definition as
   the quotation of the script equation.

### Statements about values

[The value theorems](../../../Silmaril/Logic/HOL4/FromLem/Thms.lean) require
`Standard` interpretations of the linked type operators and `Agrees` on
the linked globals at every ground substitution. The clauses concern only
primitive declarations. `value_ty` identifies the carriers, and
`eval_translate` proves equality of values across those carriers by induction
on the source term. The only further premise for an open term is agreement on
its local slots. `checked_value` composes this result with `Term.value_lower`
for the sorted HOL shallow interface. `definition_agrees` reads the new
constant in any model satisfying its equation at the requested instance,
using agreement in the parent reduct. `flip_realized` constructs compatible
models of the imported definition for every Lem type interpretation.

### Borrowing proofs

A [Lem assertion](../../../Silmaril/Logic/HOL4/FromLem/Assertion/Defs.lean)
becomes a family of closed HOL4 sentences. `quantify` binds the local context
using `boolTheory.FORALL_DEF`. [`assertion_iff`](../../../Silmaril/Logic/HOL4/FromLem/Assertion/Thms.lean)
characterizes satisfaction at one type assignment for every local environment.

`reflect` derives consequence in the Lem institution from consequence in the
HOL4 room. Its hypotheses distinguish three possible collisions.

- `Library.Separated` requires injective nominal names disjoint from the three
  library operators. `realize_types` then represents **any** Lem type model.
- `Parameters` reserves distinct nullary operators for the conclusion, fresh
  for the library. `Parameters.assign` varies their interpretations to
  represent **any** tuple of pointed carriers.
- Injectivity of `Link.name` lets `realize` interpret every Lem global
  independently. For value preservation in given models, aliases are
  allowed if the interpretations agree.

The HOL4 premise set comprises all ground instances of the Lem assumptions.
The conclusion uses just the fresh parameter symbols. `entails_of_proves`
takes a sorted HOL certificate with a finite hypothesis list and checks that
each hypothesis is among those instances. Extra target axioms cannot be
silently discharged. The source conclusion ranges over all Lem type models,
global interpretations, parameter assignments and local environments.

`entails_of_proves_definition` also allows the certificate to use equations
of one fresh auxiliary `Definition`. The conclusion must be the image of the
original assertion. Conservativity discharges the auxiliary equations before
reflection. Equations constraining an existing import still need evidence.

In `Examples.Projection.borrowed` the single premise says that
`flip first id true` holds at every type of the identity function. Here
`first x y = x`. The certificate uses eta conversion to prove the same
observation of the local wrapper `fun f => flip f`. The intended model of
`flip` satisfies the premise. `Projection.not_unconditional` shows that
dropping it invalidates the conclusion. In the countermodel the imported
combinator returns the default element, which is `false` at the result type.

`exists_library` proves that this name supply exists for any finite parameter
count, by countability of the specialized nominal keys. The ambient signature
can be infinite. This construction serves the model proof. It is no recipe
for a finite script or for Lem's treatment of numeric parameters. A concrete
exporter still needs to validate the reachable declarations, their names and
library-specific representations. The result is a borrowing theorem for a
given link. The family construction below supports arbitrary Lem fragment maps.

## Composing the Lem and HOL4 institutions

The [family compiler](../../../Silmaril/Logic/HOL4/FromLem/Family/Thms.lean)
uses the common [Lem target interface](lem-targets.md). It accepts **every**
`Core.Sentence`, even when a source global has a type parameter absent from
its result type. The signature maps can identify globals.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem.Family.Examples Silmaril.Logic.HOL4.FromLem.Indreln.Examples
```

* Give `Family.lower` a `Supply` of separated operator vocabularies with
  parameter symbols. For executable syntax use
  [`Family.generated`](../../../Silmaril/Logic/HOL4/FromLem/Family/Generated/Thms.lean),
  the default for [whole-link compilation](lem-link-equations.md).
  Its keys distinguish module paths, names, arities and every numeric argument.
  They inhabit an ambient abstract vocabulary. A stock exporter still needs
  legal, visible declarations. `Family.supply` uses classical choice.
  `sentence` uses the shared Lem occurrence table and binding. Each slot
  gets a distinct **generated** ground constant. The binding retains the
  entire polymorphic instance. Ground types use the structured HOL4
  translation above, including qualified applications.
* `eval_emit` works at any offset in a shared table. It checks the type
  and resolved instance at every used slot and requires related local
  environments. `sat_at` closes these locals. `named_iff` identifies this
  reading with the **named** translation at any instance satisfying
  `Standard` and `Agrees`.
* `sentence_map` proves naturality of the emitted assertions. `model_map`
  proves agreement with reduct. A family model uses one Lem interpretation
  across all assignments and layouts. Each component is the existing
  HOL4 room and admits arbitrary HOL4 sentences. Satisfaction of a compiler
  output agrees exactly with Lem by `sat_iff`.
* `lower_modelExpansive` covers every source interpretation.
  `toSorted` composes via `kernelCorridor` and `Model.toKernel`.
  `composed_entails_iff` preserves and reflects consequence for arbitrary
  sets of assertions through both stages.
  The [source interface](../../../Silmaril/Logic/HOL4/FromLem/Family/Source.lean)
  sends the elaborator's actual claims and certificates through this map.

Coverage concerns the **family**. `Targets.Family.specialize` sends
consequence in an unrestricted component to the family at a fixed binding.
The reverse direction requires additional evidence such as `CoversTheories`.
The [counterexample](../../../Silmaril/Logic/HOL4/FromLem/Family/Examples.lean)
uses one source instance twice. The generated names differ. An unrestricted
model separates them, although they agree in every induced model.

[Names.allocate](../../../Silmaril/Logic/HOL4/FromLem/Names/Thms.lean) is
computable. Give it a theory other than `min`, a finite occupied list and
an indexed batch of preferred spellings. It retains free spellings and
extends colliding ones with underscores. Each output is distinct, avoids
the occupied list and the reserved constants, and has unambiguous lookup
in `Names.signature`. Supply lexical stems suitable for the intended tool.
The generated constants are private to their layout. This allocator does
not determine the identity of an imported symbol or reproduce Lem's printer.

## One HOL4 signature for a checked history

Import [`HOL4.FromLem.Shared.Thms`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Thms.lean)
for the compiler and room laws. For a successful Lem build `b`,
[`ToHOL.Shared.collect`](../../../Silmaril/Logic/Lem/ToHOL/Shared/Defs.lean)
retains both sides of each ordinary definition and the selected claims in
final symbol coordinates. [`Shared.compile`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Syntax.lean)
produces two ordered lists of universally closed HOL4 terms with explicit
type parameters. [`equation_labels`, `goals_eq` and `axioms_iff`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Translation.lean)
preserve keys, claim jobs and repetitions. Only ground instances of
defining equations enter the presentation's assumption set.

### Declaration identity

A [`Scope`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Defs.lean) assigns
a qualified key and proof of scheme lookup to each used **resolved symbol
and scheme**. Instantiations reuse that key. Anonymous projections with
the same type can have different keys. Use `ofLink` or `Port.ofVisible`
to keep checked external names. To generate a separate signature, check
`recognized b`, install `equality` on the finite support, then use
`(prepare b Family.Generated.library).val`. Recognition tests the linker's
one-sided comparison on each symbol against itself. This suffices for
exact deduplication without evaluating the terms. Another sound equality
on the support also works.

[`prepare`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Ports.lean)
computes the distinct declarations once. A lookup searches that list and
uses the corresponding number. `names_key` proves the allocator never
has to change these spellings in its private signature. `compile_prepare`
proves equality with the entire result of `compile (allocate b …)`.
For any scope, `schema_occurrences` and `sentence_occurrences` give the
exact sequence of qualified constants, schemes and type arguments before
and after substitution. This also checks the identities in the bodies
of lambdas and on both sides of equations.

HOL4 [matches a constant instance by its type][terms]. If a scheme hides
a parameter, the generated declaration takes one extra argument of type
`w → w`, where `w` is the iterated arrow from all parameters to `bool`.
The term supplies the identity function. This makes every parameter
recoverable from the declared type. Ordinary schemes stay unchanged.
These private declarations, including generated copies of primitives,
are local to this history. Numbering gives no evidence for a foreign
name, an occupied signature or a second history.

### What determines a model

Choose one permitted input table `I`. It includes the original imports
and every primitive installation. The source policy can inspect previous
definitions at each installation. `restore` recomputes the ordinary
definitions. In a separately supplied HOL4 model `N`,
[`fits_restore_iff`](../../../Silmaril/Logic/HOL4/FromLem/Shared/History.lean)
requires the following.

1. `Standard` gives the specified pointed number, list, product and
   nominal carriers, including numeric indices.
2. `Implements` compares an input with its declared HOL4 value wherever
   `includeImports` maps it to a syntactic occurrence, in either list,
   at every ground substitution of that row. Function values are compared
   extensionally. For a selector this includes inputs on which its
   constructor test fails.
3. `N` satisfies every instance of the compiled defining equations.

`aligned_iff` derives agreement for ordinary definitions by induction
through the actual history. No native check is needed on unused inputs,
unobserved primitive instances or calls that pass a function other
than the identity as the extra argument. The source policy can still
constrain those inputs.
`agreement` gives an equivalence at the selected pointed assignment,
universally over the row's locals. `preserves_goal` transfers a true
schema to **every** instance in **every** fitting model.

For existence, use separated type operators and injective qualified
keys. `simultaneous` gives **one** fitting model per admitted source
interpretation. It realizes every used declaration even at additional
instances. `Represents.uses` and `eval_emit` therefore cover new open
clients over these declarations with corresponding local values.
Each true row holds at all substitutions and each false row fails
somewhere in that same model. The proof reserves a vector of fresh
nullary operators per row to hold possible counterexamples. The vocabulary
`Family.generated (capacity b)` suffices. Selecting carriers and values
uses classical choice. The proof does not decide claims or require
one model to name every pointed type.

[`initial`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Source.lean)
starts from an admitted initial model when the history reduct is bijective.
Only the permitted input table extending it is unique.
[`fresh_bijective`](../../../Silmaril/Logic/Lem/Development/Coverage/Thms.lean)
supplies this hypothesis for `freshReference` on fixed initial carriers.
`installation` combines justified source operands with the native values
of retained symbols at the exact installation. `original_goals` and
`original_iff` relate the ordered goals to matched lexical trees. Their
semantic use requires realization of the lexical basis and extra forms.

### Consequence for original Lem files

For arbitrary polymorphic premises, [`corridor`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Rooms.lean)
uses one input table across pointed assignments. `Joint.hol_iff` compares
each judgment with the shared HOL sequent. Model expansion gives
`entails_iff` in the joint room. Equivalently, `native_entails_iff`
tests the premises across **all** fitting models of the same input before
testing the conclusion. For ground premises `entails_at` needs only one
fitting model. In the other direction `reflect` borrows an unrestricted
HOL4 consequence, and `of_proves` borrows a sorted HOL derivation from
equation and premise instances. These results do not generate prover proofs.

Import [`Shared.Whole`](../../../Silmaril/Logic/HOL4/FromLem/Shared/Whole.lean)
to state the result on the **original lexical trees**. Start with a
successful link and a certificate matching the source to the issued
jobs. The [common HOL reader](../../../Silmaril/Logic/Lem/ToHOL/Shared/Whole.lean)
supplies `Reading`, `job` and `covers`. `Whole.goals` identifies the entire
ordered HOL4 list, including repetitions. Select premises by reading.
An `assert`, lemma or theorem in the list is a proposition to check.
Its label, presence and successful reconstruction grant no permission
to assume it.

Three separate obligations govern the result.

1. The source policy permits the input table. `Whole.installation` uses
   `Justified` to choose the original operands once and interpret them in
   each admitted model at the installation site. In every fitting native
   model the retained uses agree with that intermediate interpretation.
2. At each selected claim's origin, `Realized` checks the data and list
   basis and the meanings of the additional forms. `Whole.project_iff`
   identifies satisfaction across the joint model's assignments with
   truth on the lexical tree. `Whole.denote` handles open expressions
   with corresponding locals and composed type substitutions.
   `Whole.uses` derives the required agreement from row membership and
   model fit. For Standard public definitions, `Whole.definition` reads
   the certified source body at the actual occurrence's type arguments.
3. `Whole.of_proves` requires every hypothesis of the sorted HOL
   derivation to be an instance of a defining equation or a selected
   premise. Its conclusion is conditional on truth of those premises.

With separated operators, injective keys and fresh parameters for the
common row width, `Whole.rooms_iff` gives consequence in both directions.
Only the selected premises and conclusion need lexical realization for
each permitted input. `Whole.countermodel` needs it at just **one** admitted
input where the premises hold and the conclusion fails. It produces a
fitting HOL4 model satisfying *all* equation and premise instances while
refuting the designated conclusion. With the larger `capacity b` reserve,
`Whole.simultaneous` gives one model for every realized reading together.

### Replaying two linked examples

```sh
lake build --wfail +Silmaril.Logic.HOL4.FromLem.Shared.Tests +Silmaril.Logic.HOL4.FromLem.Shared.WholeTests
HOL=/path/to/HOL LEM=/path/to/lem bash tests/hol4/shared.sh
```

The [Switch example](../../../Silmaril/Logic/HOL4/FromLem/Shared/Tests.lean)
declares `Cold` and `Warm` with identical payload types. Lean proves both
reads, proves `hot (Warm x)` and refutes the universal `hot (Cold x)`.
A second input makes the constructor tests always miss. The same defining
equations still hold, but `hot (Warm x)` fails. The pinned policy excludes
this input.

The [Wire example](../../../Silmaril/Logic/HOL4/FromLem/Shared/WholeTests.lean)
reuses the [two original files and datatype reader](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/WholeTests.lean)
and independently links them for HOL. The claim `routed` uses `choose`
at the packet type. The assertions `yes` and `no` use the same declaration
at Boolean type. Lean proves `routed` and `yes` on the source trees.
With only `yes` selected, one model satisfies the equations and all
instances of `yes` and `routed`, and refutes `no`. The latter is outside
the allowed assumptions and has no sorted derivation from them.

The [replay](../../../tests/hol4/shared.sh) checks 23 uses of 9 declarations
for Switch and 10 uses of 4 for Wire. It exports the exact texts, hashes
the pinned Lem outputs and builds both pairs of unchanged theories.
The [Switch](../../../tests/hol4/verifySwitchScript.sml) and
[Wire](../../../tests/hol4/verifyWireScript.sml) verifiers match the
polymorphic case rules and defining equations. They read all seven
auxiliary statements, prove five and prove the negations of the other
two. They skip Lem's auxiliary proof stubs.
[Statement checks](../../../tests/hol4/CheckedGoals.sml) reject
specialization, free variables, hypotheses and oracle tags. These
independent HOL4 tests do not identify the printed terms with the
mathematical presentation, import proofs into Lean or certify text emission.

The [comparison and cast replay](#comparisons-across-different-carriers)
also compiles seven complete library files and both clients in one
signature. The [driver](../../../tests/hol4/Domains.lean) checks 512
equations, 609 claims and 14,900 uses of 708 declarations. This part
inspects syntax without evaluating primitives. The separate native
comparison and cast checks cover the eight client definitions. The
counts do not classify the 609 claims as true.

## Lexical claims and definitions at arbitrary lengths

Two applications of `Matrix.cell` can have the same type
`vector bool 4 -> bool` and select different elements. Keep the
callee's size arguments even when they disappear from the result.
The [numeric reader](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Thms.lean)
chooses one intrinsically typed tree for the original expression at
each admitted size assignment **before** the lexical model, pointed
type arguments or local values are supplied. For a family reference,
[`occurrence_code`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Occurrence.lean)
identifies the exact symbol at the evaluated size substitution and the
instantiated type arguments. For a successful explicit Standard import,
[`specialize_code`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Imports.lean)
identifies the returned term from the two ordered argument lists.
Its value law even allows a change of carriers.

For the following source laws, fix the prepared vector carriers. Use
one final model whose Core reduct realizes the lexical data and vector
operations. Interpret incoming symbols by restriction along the actual
suffix of the history. Imported functions and dictionary values can
vary. The additional [`payloads` test](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Defs.lean)
preserves the raw scalar in an inserted numeral conversion and the
data operations used for projection. It checks all leaves of that
syntactic shape, including any unrelated ones. For a
[quantifier in the matrix](lem-shallow.md#quantifiers-inside-a-sized-matrix),
`payloads_bind` pins the inserted universal symbol and recurses into
the body. A bare global imposes no such condition.

* [`Claim.matrixHolds_target_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Claims.lean)
  identifies satisfaction with the original matrix closed over its
  written binders at one arbitrary natural size assignment.
  [`Goal.family_target_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/History.lean)
  does this for the entire sentence set of an interleaved sized claim.
  Both the source and target use the symbols visible at that cut.
  The [history checker](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Thms.lean)
  proves placement and coverage. [`Goal.family_entails_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Consequence.lean)
  transfers the all-length conclusion in both directions with arbitrary
  Core premises. It needs expansion of the admitted models and the
  lexical basis laws in the premise models. Each of the three
  [room maps](../../../Silmaril/Logic/Lem/Development/Targets/Instances.lean)
  supplies expansion. Checking a claim does not prove it.
* [`Varying.linked`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Linked.lean)
  recovers a Standard family installation with trees for the operand
  after the equal sign. Use the installation followed by the suffix for
  the RHS, and the suffix alone for the export. By
  [`Definition.equations_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Equations.lean),
  the model satisfies every additional equation exactly when its export
  computes the source function on every admitted input.
  [`runtime_equations`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Runtime.lean)
  gives a simultaneous witness in the expansion of the final runtime.
* [`Class.Qualified.equations_varying_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Classes.lean)
  uses [`Class.Whole.value`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Defs.lean)
  on the operands of a checked length-qualified definition. Supply
  `Outer.binding` and the export at its key. Each inserted head retains
  the lexical dictionary slot or factory selected at the required class
  and width. Projection or a user-defined method law requires its own
  justification. The [source rules](lem-numeric.md) still determine
  which declarations and calls are accepted.

Use `Development.Target.hol`, `.hol4 V` or `.isabelle` as the equation
compiler. These results concern satisfaction in coherent families.
They neither add infinitely many rows to the joint signature nor
generate a finite prover script for all lengths.

```sh
v=Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
lake build --wfail +$v.Tests +$v.HiddenTests
```

The first test varies an imported predicate only at length one and
tracks the change in all three rooms, including the unchanged result
at zero. Such a candidate need not solve the import's definition.
The second checks two successful imports of the parsed matrix for
both backend selections. With row one and column zero, shapes
`1 × 4` and `2 × 2` select positions one and two. Each target refutes
the equation identifying those functions. Both tests audit transitive
axioms.

## Checking named library uses

[Mapping.fromUpdates](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Directives.lean)
reads the shared Lem processor's final HOL function slot for each requested
canonical key. Supply the current theory, the parent's occupied qualified
keys, the updates in source order and pairs of source keys and preferred
local spellings. The result certifies the slot selections and the plan.

| Active function directive | Origin and check |
| --- | --- |
| Direct, parameterless `target_rep` with one backend quotation of the form `thy$name` | Import that exact occupied identity. Never allocate or define it. |
| `rename` only | Keep the requested name in the current theory. Reject a collision. |
| Neither | Allocate a fresh local after reserving all fixed names. |

[The planner](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Defs.lean)
rejects duplicate source or target keys, invalid spellings, unsupported
term templates and combined replacement and rename requests.
`Planned.origin` distinguishes imports from locals relative to the supplied
inventory. `QName.external` means the name is outside the reserved kernel
vocabulary. It does **not** determine which library owns a declaration.
The inventory, keyword rules, ancestry and active modules must come from
the caller. This is a restricted policy for resolved functions. It does
not simulate [Lem's printer and collision handling][renames] or discharge
type, class, infix, inline or module obligations.

[The checker](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Check.lean)
traverses the typed linker term. For each occurrence it checks the source
identity and the visible HOL4 scheme, including parameter order and coverage.
Forgetting the annotations recovers the input term exactly.
[`checkClaim`](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Source.lean)
tracks canonical names through the definitions of any HOL build,
including builds with declaration adapters. A client with additional
primitives can pass its own certified identities to `lookup`.
A missing name or wrong scheme fails at the use. `newLocal` checks freshness
in both signatures. `Fresh.define` installs a checked body and
`Fresh.installed_agrees` uses its equation at the instance of a later call
in the abstract model. Use `Fresh.installed_runtime` for the designated
implementations of a build with adapters.

[The semantic theorems](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Thms.lean)
require standard type carriers and `Compatible` at the chosen ground
assignment. By `onUses_iff` the latter ranges over precisely the occurrence
list, with each reference's type arguments composed with that assignment.
`value`, `sat` and `family_iff` give the original closed value, open Boolean
satisfaction and agreement with the induced HOL4 family component.
`realizable` constructs interpretations for the checked names. It makes no
claim that arbitrary imported library laws hold in those interpretations.

[The examples](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Examples/Thms.lean)
parse the library directive for `Function.flip` and a rename for the local
wrapper, using explicitly constructed declaration scopes and typed bodies.
The checked definition equals the independent HOL4 quotation.
`used_import` derives compatibility from the instance of `C_DEF`.
`needs_equation` refutes compatibility in a well-typed model interpreting
`C` by the default function. `realized` witnesses both defining equations
simultaneously for any separated type library and Lem type model.
A separate regression links the elaborator's two original source files,
checks the exact named term for `B.q` and proves it from the equation for
`a$x`.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem.Mapping.Examples.Thms \
  Silmaril.Logic.HOL4.FromLem.Indreln.Source
```

## Equality and products in Basic_classes

[Lem's HOL selections][eqclass] use structural equality for the class
operator and for [`pairEqual`][eqpair]. A saturated comparison lowers to
sorted `HOL.Expr.eq` at the operand type. HOL4's `min$=` is reserved.
There is no declaration to import, generate or rename for it.
[`Basic.eqT`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Defs.lean) quotes the curried function for higher-order uses and
`neT` compares its result with false. Function equality is extensional.

| Source choice | HOL4 interpretation |
| --- | --- |
| `unsafe_structural_equality`, infix `=` | The [library implementation](../../../Silmaril/Logic/Lem/Library/Basic/Operations.lean) quantifies over all Boolean predicates. The canonical key, scheme and realized operation justify replacement by kernel equality. |
| `unsafe_structural_inequality`, infix `<>` | Lem supplies a negated equality body. The HOL example emits negation. `neT_not` proves pointwise agreement with Boolean negation. |
| [Five default order comparisons][eqdefaults] | Explicitly undefined for HOL. Using one fails in Lem. No native operation is supplied. |
| `pairEqualBy` | The prover profile records an unavailable specification. The separate `Product.byT` implements the componentwise algorithm without assigning a meaning to a missing HOL directive. |

Import [`Basic.Library`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Library.lean)
for the following results.

- `structural_kernel` identifies the entire sorted comparison function
  at any ground substitution, given standard type carriers and
  `Op.structural.Realized` with the resolved lookup. `exported_kernel`
  also works on any linked public spelling with that canonical key and
  realization. It instantiates the type parameter at the kernel
  carrier directly, without assuming standard type interpretations.
  `selected_iff`
  requires class translation and the data model. It characterizes precisely
  when the selected comparator can be replaced, by the law that it returns
  true exactly on equal arguments. It grants no law to arbitrary instances.
- [`comparison`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Comparison.lean)
  reuses Lem's equation layout. Only occurrences in the two operands have
  generated slots. `structural_family` and `kernel_compare_iff` compare
  universal closure in the designated runtime and induced models.
- [`Product.sig`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Product.lean)
  records `pair$,`, `pair$FST` and `pair$SND` at their polymorphic schemes
  over `pair$prod`. [HOL4 derives the projections and reconstruction
  equation][pairlaws]. `Product.equations_iff` identifies their typed
  conjunction with `Product.Laws`. A separated vocabulary gives a single
  model satisfying every instance. In arbitrary models satisfying those
  equations the projections give a bijection with Lean pairs. A type
  declaration alone does not fix the interpretations of its constants.
- `pairBy_agrees` equates the higher-order values of the HOL4 quotation
  in the canonical product model and the Lem library algorithm. Under
  the three equations, `Laws.by_eq_iff` proves that this algorithm on
  **all** pairs agrees with structural equality exactly when both supplied
  comparators recognize equality. Necessity uses nonempty factor carriers.

### Checking before interpretation

[The HOL client](../../../Silmaril/Logic/HOL4/FromLem/Basic/Source.lean)
imports the equality specification, its infix directive and the
`pairEqualBy` specification. `Source.Checked.linked_ok` proves that
the common linker accepts the text of both files. `pairBy_type` checks
that the public name `pairEqualBy` resolves to its canonical key with
the full higher-order scheme. `unavailable` proves that the final world
has no corresponding runtime symbol. `rejected` checks an additional
file that tries to call it.

The `Checked` definitions compile with a type model, a basis of
unnamed primitives and a `Sugar.Full` inclusion as parameters. The
kernel replays linking, name resolution and the two typed claims with
**all three still abstract**. The inclusion maps a quantifier symbol
and certifies its interpretation. The proofs require no enumeration of
values or evaluation of the quantifier. `Source.basis` and `full` then
supply a genuine classical interpretation at any type model. The
concrete runtime uses this noncomputable interpretation. These checks
give no executable equality test on arbitrary function spaces.

### A generated polymorphic function

The client defines `sameFunction f g = unsafe_structural_equality f g`
with both the domain and codomain polymorphic. `Checked.same_key` and
`same_eq` identify the canonical export and the entire comparison at
any type assignment. `same_true` gives its equality law, including for
functions of type `(Nat → Bool) → Bool`.

`functionDecl` uses the translated scheme and defines the fresh
`observe$sameFunction` by a lambda over kernel equality. The
[certificates](../../../Silmaril/Logic/HOL4/FromLem/Basic/Examples.lean)
give two ways to use the declaration.

- `Checked.function_agrees` proves that the defining body agrees with
  the parsed export in every parent model, at the pointed carriers of
  the two actual HOL4 types.
- `Checked.function_kernel_iff` relates the generated constant to the
  same export. Agreement holds exactly when the kernel model satisfies
  its defining equation at that instance. No pair laws are needed.

`Definition.conservative` applies to this declaration. Given separated
type names, `function_models` expands a product model to satisfy every
instance of the defining equation and all the parent pair laws together.

### Using a named function and native operators in the same claim

[`Basic.Lowering.checkClaim`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Defs.lean)
accepts a HOL build and a claim. `check` also accepts open, polymorphic
terms and a certified partial inverse of source lookup. Both reuse
`Mapping.annotateWith`. Forgetting the selected targets recovers the
entire input term. The checker inspects symbols, schemes and declarations
without evaluating the source operations.

| Occurrence | Target | Evidence required by `Required` |
| --- | --- | --- |
| Canonical structural equality | `eqT` at the operand type | `Op.structural.Realized`, available from [`Standard.Linked.structural`](../../../Silmaril/Logic/Lem/Standard/Thms.lean) for the Basic installation job and scope |
| Anonymous intrinsic pair | Declared `pair$,` | The source data model and the ordinary coordinates at this instance. `Product.model_coordinates` witnesses the latter. |
| Other named reference | The declared symbol from `Mapping.lookup` | `AgreesAt` at the composed arguments. [`hol4_import_iff` and `hol4_after_iff`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Imports.lean) allow proofs about public exports and continuations. |

The Basic profile rejects a conflicting route for equality. A positive
symbol comparison must identify the intrinsic pair. Unidentified slots,
missing declarations and wrong schemes fail at the use. This profile
does not discover directives or inline arbitrary backend syntax.

[`eval_with`](../../../Silmaril/Logic/HOL4/FromLem/Thms.lean) extends
the existing typed translation to replacements under binders.
[`Lowering.eval`, `value` and `claim_iff`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Thms.lean)
require standard type carriers, matching locals for open terms and
`OnUses (Required …)`. The three pair equations alone allow a change
of coordinates. Transporting pair values through arbitrary functions
requires agreement on their representation.

The [continuing file](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Client.lean)
passes `fun b -> unsafe_structural_equality (b, true) (true, true)`
and the identity to `sameFunction`. A second claim changes the first
tuple's second component to `false`. Only `observe$sameFunction` needs
a route. `accepted` identifies the checker's output and
[`emitted`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Examples.lean)
identifies its intrinsic HOL4 syntax with an independent quotation.
In the expanded standard product model the general theorem gives the
two source results, true and false. In **any** kernel model the
wrapper equation and three pair equations at the Boolean instance
suffice for `kernel` and `room_iff`. Here the tuple is only observed
by equality, so injectivity suffices.

### Comparing pairs of functions and Booleans

The client also compares pairs of type `(bool -> bool) * bool`. The
first coordinates are the identity and its beta expansion. The second
coordinates agree for `yes` and differ for `no`.

`Checked.parsed` identifies the exact typed claims, including symbol
identities and type arguments. `realized` follows from the installation
job. `pairs_kernel` uses the source data model, correspondence of the
four operands and the target pair equations. `Checked.linked_kernel`
discharges the source and operand conditions. `room_iff` relates this
judgment to the HOL4 family in the linked runtime. `entails_iff` uses a
separated vocabulary to rule out inconsistent premises. The three
pair equations at this instance entail `yes`, and a product model
refutes `no`. The original `Source` theorems specialize these results
to the classical interpretation.

### Checking native assertions after Standard expands equality

The combined [Standard linker](../../../Silmaril/Logic/Lem/Standard/Defs.lean)
expands the HOL replacement of structural equality at these uses. The
result contains anonymous logical operations. The name of the generated
wrapper is still present. There are two ways to supply the spelling
before expansion.

- For a typed candidate, use
  [`Lowering.checkExpanded`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Expansion.lean).
  It annotates the candidate, unfolds only the canonical comparator
  using the checked definition history, then compares both sides after
  one beta pass. `ExpandsTo.eval` proves equality for all environments
  in every source model admitted by the history. `ExpandsTo.kernel`
  transfers open terms in the designated runtime under the carrier,
  variable and occurrence conditions above.
- For a closed assertion from HOL4, use
  [`Lowering.readClaim`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback.lean)
  with the named claim, a finite list of source instances and the native
  fields. The [shared decoder](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Defs.lean)
  checks the assertion header, reads the expression and typechecks it
  before comparing with the source. Each constant needs a unique match
  for its theory, name and ground type. The routes give the names of
  ordinary declarations. Kernel equality uses `min$=`. The source tuple
  constructor requires an import of `pair$,`. Unresolved entries are
  omitted and cannot satisfy a use.

`ReadClaim.native` translates the decoded term with curried equality
and retains the original application and binder structure.
`ReadClaim.iff` relates kernel satisfaction to the linked claim in the
source family under `Standard` and `OnUses (Required …)`.
Failed identity or expansion checks are inconclusive. The shared input
format covers ground Booleans, naturals, lists, products and functions.

The [batch with selected declarations](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Source.lean)
checks all four original assertions with the full predicate interpretation
as a parameter. The [results](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Thms.lean)
identify the exact target terms. `observe_kernel` needs just the three
product laws at `(bool → bool) × bool`. `client_kernel` uses those laws
at `bool × bool` and the wrapper equation at Boolean arguments.
`wrapper_iff` characterizes agreement of the exported function at any
ground substitution. For separated type names, `kernel_models` supplies
one model of all instances of these equations.
The [rejection tests](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Examples.lean)
include a well-typed change to a literal under a binder.

### Comparison definitions in a complete library import

[`Lowering.Comparator.check`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Comparator/Defs.lean)
takes a Standard HOL development, operand type, canonical source key,
qualified output name, polarity and dictionary flag. It requires an
ordinary definition job, checks the spelling after renames and rejects
a term representation for that key. It finds the Basic specification
job using the same scope and publication test as the Isabelle profile.
`Standard.Linked.structural` supplies its equality law. The kernel
primitive `min$=` is never allocated as a generated symbol.

The checker unfolds ordinary definitions on **both** sides, preserving
the primitive slots. It compares eta-expanded functions after beta
contraction, down to the identity and type arguments of each remaining
reference. In the full import, the two class methods still contain
projections after contraction. Their candidates use the existing
`Classes.Dictionary.pack` and `project`. The projection law justifies
the selected method. The checker can decline extensionally equivalent
bodies.

| Generated export in `observe` | Operand | Polarity | Source body after unfolding |
| --- | --- | --- | --- |
| `equal` | Boolean pair | equality | first dictionary method |
| `unequal` | Boolean pair | inequality | second dictionary method |
| `samePair` | Boolean pair | equality | direct |
| `sameFunction` | arbitrary function | equality | direct |

The [comparison theorems](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Comparator/Thms.lean)
separate three obligations.

- `Checked.definition_eq` identifies the export with the candidate in
  every model admitted by the definition history. `Checked.law` uses
  Standard's designated primitive interpretations to establish the
  comparison for every type assignment.
- `Checked.kernel_iff` needs a fresh output name, coverage of every type
  parameter and agreement of the operand carriers. Agreement of the
  entire kernel function at the chosen instance is then equivalent to
  satisfaction of the generated definition equation.
- For the pair imports and a plan naming one generated comparator,
  `Checked.models` supplies one kernel model of all the equations and
  all occurrence contracts under `Library.Separated`. It constructs the
  product interpretation and expands it by definition.

`Comparator.Export.models` handles a nonempty family of checked
comparators with distinct qualified names, fresh over the product
signature. Schemes and polarities may vary. Separation supplies the
type interpretation. Any one certificate supplies the logical equality
contract. The construction fixes the pair constructor at the standard
coordinates and uses `Definition.parallel_models` for the new symbols.
It discharges `Lowering.Required` for every reference admitted by
any plan using a subset of those generated routes. Thus the same
model also supplies leaf contracts for
[Standard's emitted equation checks](lem-emitted.md). Other imported
operations need their own contracts.

[`Readback.wrapper?` and `observation?`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Linked.lean)
use that certificate on the full linked history. The latter checks the
decoded term against a proved HOL4 formula. [`Term.same_iff`](../../../Silmaril/Logic/HOL4/Syntax/Compare.lean)
characterizes exact typed syntax equality under a shared signature.
At constants the qualified key and instantiated type determine every
parameter by scheme coverage.

[`Wrapper.witness`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Consequence.lean)
gives agreement for every accepted readback in one model. For the four
listed assertion shapes, `Observation.entails` uses the product laws at
the two instances above and the wrapper equation at Boolean functions.
It relates consequence in **all** models of these three sentences to
the linked result. `Observation.kernel` proves evaluation to the
stated Boolean even for a negative assertion. The joint witness
gives a countermodel for each false assertion. `linked_iff` and `family_iff` identify consequence in
the pinned source room and its image under the existing Lem-to-HOL4
comorphism. These are semantic results. They generate no HOL4 proofs.

[`Readback.comparisons?`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Combined.lean)
checks the four rows of the table together.
`Comparisons.signature` installs the checked schemes and
`Comparisons.routes` identifies all names in `Readback.plan`.
`Comparisons.witness` realizes the four entire functions at all ground
type substitutions in a single kernel model. In that model, every
accepted readback using those routes has the linked claim's value.

The `Combined.together` assertion calls all four functions. It compares
two Boolean pairs. The first contains the results of `unequal` and
`samePair`. The second contains `true` and the result of comparing
two Boolean identity functions. `Comparisons.entails_together` proves
this formula in every model of **five** ground sentences. These are
the pair laws on Booleans and one defining equation per function.
The first projection alone distinguishes the swapped pair operands.
`readTogether?` identifies the formula and checks the link.
`source_together` uses the joint witness to prove the linked claim
under `Library.Separated`. This result needs no decision procedure for
function equality.

### Omitting the Eq dictionary

The [class client](../../../Silmaril/Logic/HOL4/FromLem/Basic/Overrides/Defs.lean)
uses the pinned [Boolean match and printer][lem-not], [Eq
methods][eqmethods], [default instance and inline overrides][eqclass].
Both `agrees` and `disagrees` have an `Eq 'a` constraint. Their checked
Core exports take a dictionary containing two methods and a terminator.
The Lem HOL backend emits two ordinary polymorphic functions with no
dictionary argument.

`Overrides.agrees_eq` identifies the first function after **any**
dictionary argument with the verified structural import.
`not_eq` checks both Boolean inputs of the linked `Bool.not`.
`disagrees_eq` identifies the second result with the negation of the
first, and `dictionary_irrel` proves that neither function depends on
the dictionary. Kernel conversion checks both equations while the primitive basis,
quantifier map, operand type and dictionary remain abstract. The
[HOL4 theorems](../../../Silmaril/Logic/HOL4/FromLem/Basic/Overrides/Thms.lean)
distinguish an inline use from a generated declaration.

- `inline_kernel` justifies the equality body in any bound environment.
  No laws on the dictionary are needed for these selected overrides.
- `kernel_iff` uses [`Definition.eval_heq_iff`](../../../Silmaril/Logic/HOL4/Definition/Thms.lean).
  A fresh `dispatch$agrees` or `dispatch$disagrees` has the source value
  exactly when its defining equation holds at that instance. `models`
  constructs one model of both definitions at all instances for any
  given type interpretation.
- HOL4 parses `<>` as equality under [`bool$~`][hol-not]. The sorted
  equation for `disagrees` uses equality to false. The replay inspects
  both operands and the outer negation, then proves the two expanded
  function equations in HOL4.

The same source includes `defaultLess` with an empty HOL directive.
The common linker retains its signature, identical to that of
structural equality. `defaultLess_vacant` and `defaultLess_rejected`
check that it has neither a constant nor a family and that a direct
use fails. These tests do not assume that matching schemes or printer
spellings imply matching implementations.

```sh
lake build --wfail Silmaril.Logic.HOL4.Definition.Parallel.Tests \
  Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Tests \
  Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Examples \
  Silmaril.Logic.HOL4.FromLem.Basic.Overrides.Thms
# Optional, with HOL and LEM set to built checkouts at the cited revisions
bash tests/hol4/basic-classes.sh
```

### Running the native assertions

The [upstream replay](../../../tests/hol4/basic-classes.sh) hashes all
eleven generated scripts before and after running HOL4. The supplied
[`lemLib` callback](../../../tests/hol4/lemLib.sml) receives each
quotation in its original auxiliary theory. It checks the proved
conclusion up to binder names, requires no free term variables or
hypotheses and allows only empty tags or HOL4's [disk-import tag][tag].
It records client terms using the [shared reader](../../../tests/lem/emitted/observe.sml).
The [theory checks](../../../tests/hol4/verifyScript.sml) inspect
qualified names, schemes, comparison operands and the beta reductions.

| Input | Native result | Comparison with Standard |
| --- | --- | --- |
| `Bool` and `Basic_classes` | 22 Boolean and 9 ordering assertions proved | Ordered labels and ground truth values |
| `Observe` and `Client` | `yes` and `composed` proved, `no` and `different` refuted | Exact fields, checked bodies, all-model result under the three equations |
| `Combined` | `together` proved | Typed readback and consequence under the five ground sentences |

The [ordering directives][lem-ordering] refer to the imported
[`ternaryComparisons$ordering`][hol-ordering] and its `LESS`,
`EQUAL` and `GREATER` constructors. HOL4 checks those identities
and proves the three polymorphic branch equations for the generated
`lem_basic_classes$ordering_cases`. It proves that `genericCompare`
tests the less-than predicate first, then the supplied equality
predicate. Neither predicate is assumed to define a total order.
The comparison of the 31 library assertions checks labels and results.
It does not identify their syntax in Lean.

Generate each library separately with `-auxiliary_level auto`. The
default auxiliary output includes unfinished `ALL_TAC` templates and
HOL4 rejects the unparenthesized `~ (x = y) = x <> y` in the first
Basic_classes template. The replay uses all emitted assertions and
makes no use of these templates.

The [test driver](../../../tests/hol4/Readback.lean) compares every field
of the original four claims with the inputs accepted in Lean. It links the complete pinned
`bool.lem`, `basic_classes.lem`, `observe.lem` and `client.lem` with
Standard. It checks all four definitions and their opposite polarities,
checks each readback against that build, and rejects the opposite body
with the same header. Changing `sameFunction f g` to compare `f` with
itself preserves the public type and still links. The definition
check rejects that change. `Standard.linkAfter` continues the same
development with `combined.lem`. The reader rejects replacing the
inner call to `unequal` by `equal` at the same type. Lem separately
rejects five explicitly undefined operations and one unavailable operation.
The
[test predicate supply](../../../tests/lem/library/numbers/Logical.lean)
equals full quantification. The driver's library equals the separated
vocabulary from `Family.supply`. Neither the predicate nor the
nominal name and arity lookups have external evaluators. The client
checks never execute polymorphic equality. A separate pass evaluates
only the 31 ground library assertions.

The proofs apply to successful checks in developments of any size.
The [kernel regression](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Readback/Tests.lean)
reduces an import with selected declarations. Acceptance on the
complete files and their continuation is checked by the executable replay. The Lean kernel
does not replay that whole batch, certify the printer or transport,
or check SML proof traces.

### Comparisons across different carriers

The [Domains client](../../../tests/hol4/domains.lem) imports
`Basic_classes`, `Maybe`, `Num` and `List`. Its six definitions compare options,
naturals, lists, functions returning optional lists, and two word types.
The [HOL4 checker](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Domains/Defs.lean)
requires four recorded type printers and checks each exported name,
scheme and unfolded body. It uses Standard's existing option recognizer
and numerical tokens. The functions are generated. The type operators
and kernel equality are imported.

The [Num declarations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L164-L175)
use the tokens `word32` and `word64`. Neither token names a nullary
kernel operator. At the HOL4 pin they expand to `fcp$cart` applied to
`min$bool` and an index built by applying `fcp$bit0` five or six times
to `one$one`. See the [type definition and coordinate equality](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/fcpScript.sml#L165-L236),
[index doubling](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/fcpScript.sml#L369-L373)
and [injectivity of unsigned conversion](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L972-L975).

- [`Word.encode`](../../../Silmaril/Logic/HOL4/FromLem/Word/Thms.lean)
  identifies the linked Standard carrier with a bit vector and proves
  a bijection onto the native finite product. It numbers the coordinates
  and reads bits from least to most significant. Equality is invariant
  under this choice of numbering.
- [`Comparator.Checked.kernel_via_iff`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Comparator/Thms.lean)
  takes a checked comparison, a fresh native name with all parameters
  covered, and a bijection of the operand carriers at the chosen
  substitution. The lowered named reference evaluates to the entire
  transported function exactly when its defining equation holds.
  `via_apply` recovers the source result on encoded inputs.
- [`Domains.models`](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Domains/Thms.lean)
  realizes all six checked definitions in one kernel model extending
  the product model. `available` supplies the required Standard family
  and unused operator names. The option type is pinned to
  `option$option`. The two word uses specialize the native operand
  type directly, leaving the ordinary nominal translation unchanged.

The [kernel test](../../../Silmaril/Logic/HOL4/FromLem/Basic/Lowering/Domains/Tests.lean)
checks a direct `int64` call in a small parsed import with the predicate
supply abstract. The [optional replay](../../../tests/hol4/domains.sh)
links the complete Bool, Basic_classes, Function, Tuple, Maybe, Num and
List files and the client. Run it from the root
with the same built checkouts as above.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Tests
LEM=/path/to/lem HOL=/path/to/HOL bash tests/hol4/domains.sh
```

The [native test](../../../tests/hol4/verifyDomainsScript.sml) inspects the
operands, proves each closed function equation, and checks both
coordinate and unsigned equality on words. It checks conclusions,
hypotheses and theorem tags. The [Lean driver](../../../tests/hol4/Domains.lean)
compares the stored qualified schemes and polarities with the rows
identified by `fields_eq`. It rejects opposite polarities and a
wrong width. The replay hashes nine generated scripts, including the
cast client below, and the upstream `lemScript.sml` required by List.
It supplies the old `Lib.with_flag` API locally in Num and List and
checks the original bytes again after compilation.

These results concern comparison. The finite product interpretation
does not implement the infinite-index case of HOL4's `finite_image`.
Neither word arithmetic nor the numbered bit operations acquire a
contract from equality alone. The field comparison and acceptance of
the complete import are executable checks. The model theorem supplies
no HOL4 proof script and assumes no laws for unused library constants.

### Signed casts through a shared primitive

[Num.int32FromInt64](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2255-L2259)
and [Num.int64FromInt32](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2324-L2328)
are ordinary definitions. Both HOL printers use a typed application
of the **same** imported constant, `words$sw2sw`. The two parameters
of its [scheme](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Defs.lean)
are the input and output index types. Reversing their order changes
the instance. The [client](../../../tests/hol4/casts.lem) contributes two
distinct generated names, `casts$narrow` and `casts$widen`.

HOL4 [defines the conversion](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L65-L68)
and proves a [bounded coordinate law](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L1579-L1593).
In the finite model, `Signed.Law` says that each output bit comes
from the same input position if present, and otherwise from the sign bit.
The narrowing disjunct in HOL4's theorem is redundant for an in-range
output index.

- [`Signed.kernel_iff`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Thms.lean)
  proves that this law is necessary and sufficient for the lowered
  reference to implement Lean sign extension on all inputs. It uses
  `Word.bits` and its inverse for both widths.
- `models` extends any parent lacking that key, retaining its visible
  interpretation, with one assignment satisfying the law at all
  pairs of power-of-two widths. The scheme is polymorphic. Other
  instances are unconstrained. `clients` witnesses the law and both
  generated equations simultaneously. Given the law, `wrapper_iff`
  characterizes evaluation of a generated function by satisfaction
  of its equation. `extend_clients` preserves the reduct to every
  signature that avoids the three qualified names.
- [`narrow_iff` and `widen_iff`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Linked.lean)
  specialize the kernel result to the exports of the
  [parsed Num conversion development](../../../Silmaril/Logic/Lem/Library/Numbers/Conversions/Source/Thms.lean).
  This selection binds the integer order field directly. Its source
  equations are proved independently of the foreign printers.

For an arbitrary Standard history, [`Signed.Client.check`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Client/Defs.lean)
checks both type directives, the typed HOL printer, the two canonical
source keys, the ordinary definition and the generated name. It unfolds
only the client, leaving the original Num function named. The symbol
comparison is independent of any evaluation.
[`Checked.definition_eq`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Client/Thms.lean)
proves equality of the two functions in every model admitted by the
definition history. In the designated runtime, `via_iff` characterizes
agreement with the finite resize operation by the original Num export's
sign-extension law. Given that law and the native coordinate contract,
`Checked.kernel_iff` reduces agreement at the generated name to its
defining equation. `Client.models` witnesses the primitive law and
both equations alongside all six checked comparisons and the product
operations. It uses the same type family as `Domains.models`.

With the native laws at both instances, widening then narrowing
is the identity. Narrowing then widening an encoded 64-bit word
recovers it exactly when its signed value lies in `[-2^31, 2^31)`.
At `2^31` the result is `-2^31`. By `unsigned_iff` any truncation
agrees with unsigned resizing. Widening agrees only when the source
sign bit is clear. A test of narrowing alone cannot detect accidental
use of [`words$w2w`](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L1566-L1578).

The native replay proves both wrapper equations, bit laws, round-trip
conditions, the overflow example and the comparison with `w2w`.
Standard continues the complete import with `casts.lem`. The driver
checks all eight functions there, compares the two qualified HOL4
constant pairs and their instantiated types, and exercises boundary
values at the original and generated names. It rejects both reversed
widths and an altered wrapper that negates the result.

### Checking the ordinary cast in the full import

[`Signed.Ordinary.batch?`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Ordinary/Defs.lean)
checks the six comparisons and both casts in the same Standard history.
It also inspects the two ordinary Num definitions that `Client.check`
leaves named. The proof follows three dictionaries.

1. Expand the ordinary conversion, its integer helper and the selected
   instance definitions. Check the second projection of
   [Ord integer](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1209-L1215)
   against integer less-than. The four other methods may be arbitrary
   typed terms. The checker reconstructs the entire packed dictionary.
2. Check the Numeral projection, its integer coercion and the literal zero,
   and the NumNegate projection at the output width. The linked world uses
   [`Scalar.symbolEq`](../../../Silmaril/Logic/Lem/Library/Scalar/Symbols.lean)
   to compare operation tags and numeral payloads. These checks do not
   evaluate functions or quantifiers.
3. Require the canonical keys, schemes and actual installation jobs
   for the signed input reading, absolute magnitude, word construction
   and negation. `Linked.number` supplies the selected catalogue values.
   The [proof](../../../Silmaril/Proofs/Logic/HOL4/FromLem/Word/Signed/Ordinary.lean)
   uses `Dictionary.project_pack` and `Numbers.Conversions.cast_value`.

[`Checked.definition_eq`](../../../Silmaril/Logic/HOL4/FromLem/Word/Signed/Ordinary/Thms.lean)
gives equality with the inspected term in every admitted interpretation.
In Standard's designated interpretation, `Checked.signed` and `Cast.signed`
give sign extension on **all inputs** for the Num export and its client.
`Cast.kernel_iff` still requires the HOL4 bit law. `Batch.models` supplies
that law together with all eight functions and the product operations.
`Domains.available` supplies the required type interpretation.

The replay runs the proof-producing checker on complete files. The
soundness theorem is kernel checked for any returned certificate.
Acceptance of the literal seven-file batch is observed by execution.
There is no kernel reduction of the entire input, certification of the
emitter, or claim about unused primitives. Two temporary changes to Num
leave the widening wrapper and its HOL representation intact. In both
cases the wrapper check succeeds and widening maps 1 to −1.
Changing the integer less-than field to greater-than fails both ordinary
cast checks. Changing the threshold from 0 to 2 in `int64FromInteger`
fails the widening check and leaves narrowing certified.

## Named datatypes and imported options

The [constructor linker](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Defs.lean)
specializes length parameters and retains type polymorphism. `bind` looks up
every branch by canonical Lem identity, checks coverage of the type variables
and matches the full scheme at the qualified HOL4 key. It rejects a missing
branch or a wrong scheme. A plan forbids collisions. The resulting `Bindings.link`
can be used directly with `closed_agrees` or `checked_value`.
For a larger Lem world, `visible_agrees` supplies the constructor leaf of
`Mapping.Compatible` using the world's lookup and `Pattern.Includes`.
Lem's internal payload, test and selector operations remain distinct from
the public curried constructors.

[The file-adapter bridge](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Linked.lean)
uses the [linker's declaration certificate](../../../Silmaril/Logic/Lem/Datatype/Adapter/Thms.lean).
`linked_at` applies after any further files and requires HOL4 agreement
with only the constructor instance in question. It recovers the curried
runtime function from the linker's equations on ordered arguments.
`family_after` also handles explicitly specialized numeric families.
[`Mapping.claim_run`](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Source.lean)
compares a translated claim with the designated runtime of its world.
It requires compatibility of the annotation at each use. Primitive slots
without reverse keys still require a lookup supplied by the caller.

[The laws](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Thms.lean)
use [Lem's existing datatype model](lem-datatypes.md). `realized` builds
a simultaneous interpretation of the named constructors at all ground
instances from a separated type library and a checked group. The group
has a finite inhabitant for each member. In a **given** model, `make` reads
the actual constant, converts its value using `Standard` and applies the
arguments in order. `Implements` compares these curried primitives with
the Lem constructors at the indicated instance. From this hypothesis
follow injectivity, disjointness, exhaustion, simultaneous induction
and existence and uniqueness of a fold, including recursion through
products and lists. These are Lean laws of the named values. No imported
recursor symbol receives a new equation by virtue of its name.

### Library example

[The import checker](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Imports.lean)
consumes the shared [directive processor](lem-directives.md). It requires an
active direct representation of each head and constructor, an imported route,
and exact agreement with the operator table and constant signature. A bare
quotation must resolve uniquely in the supplied inventory of the appropriate
namespace. This profile accepts type arguments unchanged in their original
order and excludes length parameters, combined renames and arbitrary templates.
The caller must supply the actual visible inventories.

[Lem's Maybe library][maybe] uses an existing HOL4 type. Its type declaration
is commented out in the generated script. HOL4 [introduces the type using
a sum and proves its recursion and induction theorems][option]. Despite the
name `option_Axiom`, the recursion theorem has a proof. The case constant
is derived from it.

| Lem identity | HOL4 identity | Type or argument order |
| --- | --- | --- |
| `Maybe.maybe` (type) | `option$option` | One parameter |
| `Maybe.Nothing` | `option$NONE` | `'a option` |
| `Maybe.Just` | `option$SOME` | `'a → 'a option` |
| [`Maybe.maybe d f mb`][maybecase] | [`option$option_CASE`][optioncase] | `mb d f` |

[The source certificate](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Maybe/Source.lean)
uses the type declaration and HOL directives from the library, with whitespace
normalized. `parsed` identifies the elaborated group **and** the checked binding
table with the ones used in the proofs. `parsed_case` separately checks the
three-formal permutation in the value directive, in a supplied scope, and
returns the typed HOL4 lambda. The Lean source arms use the group's test and
selector. The library's whole file and match expression are outside this
parsing certificate.

[The example theorems](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Maybe/Thms.lean)
give two ways to use these declarations.

- `case_agrees` uses standard carriers, agreement on the two constructors
  and the two HOL4 branch equations at the requested types. It gives equality
  of the entire reordered function with the source arms by exhaustion.
  `observed_entails` and `kernel_observed` need just the `SOME` equation.
  `missing_entails` uses only the `NONE` equation.
- `exists_model` constructs an interpretation satisfying all these hypotheses
  at once. The [shallow eliminator](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Maybe/Case.lean)
  selects a preimage under `SOME` if one exists. Disjointness and injectivity
  prove the two equations. [`Library.Pin`](../../../Silmaril/Logic/HOL4/FromLem/Names/Pin.lean)
  reserves the actual qualified type identity in a fresh slot and preserves
  separation. `available` witnesses a suitable initial operator table.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Thms
```

For an independent replay with the checkouts described below, put the
following lines in `observe.lem`.

```lem
open import Maybe
let pick x = maybe false (fun b -> b) x
let both b = pick (Just b)
let missing = pick Nothing
```

Run `"$LEM/bin/lem" -hol observe.lem`. The script has SHA-256
`5939aff99d89656b552e9636a4d287b45d0135d37dc412440e82cd8dce44ea78`.
Include `maybe.lem` after `function.lem` when building the library scripts.
In a theory importing `observeTheory`, prove
`(!b. observe$both b = b) /\ (observe$missing = F)` with
`SIMP_TAC (srw_ss()) [pick_def, both_def, missing_def]`.

## Fresh datatype declarations

Use [`Generated.check`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Defs.lean)
for a new variant group. Supply the checked spelling plan, target theory,
active Lem updates, previous type inventory, parent constant signature
and type library with reserved operator slots. The checker requires a
nonempty group, finite constructor witnesses, distinct available slots
and complete constructor coverage. It adds the resolved schemes using
`FreshName`. It rejects a clash with a parent constant even if the
spelling plan missed it. An imported representation is ineligible.
`Introduction.local_route` proves that each constructor has a fresh
local key and either no fixed request or the exact requested rename.

[Model expansion](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Thms.lean)
separates carrier installation from constant declaration.

- `Introduction.expands` preserves the full standard parent if its
  type carriers already realize the group.
- `Introduction.simultaneous` starts with any standard parent and a
  separated library. It installs all members of the checked finite-tree
  model and interprets the declared constructor schemes at all ground
  instances. [`Model.AgreeOff.denote`](../../../Silmaril/Logic/HOL4/TypeDefinition/Old/Thms.lean)
  preserves terms avoiding the changed operators, including in binders,
  polymorphic instances and selection. Open environments must agree on
  their variables. For a length-free group, `region_eq_slots` identifies
  this region with the finite checked slots. `single` specializes the
  result to one such member.

The previous type inventory must describe the actual parent. For groups
with numeric parameters the model changes the heads at **all** sizes.
The declaration checks the slots and introduces constructors at **one**
size assignment. Preservation then requires avoiding the whole region.

### Simultaneous regular groups in a Standard link

[`Generated.published?`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Linked/Defs.lean)
takes the HOL link, expected schema, library, theory, old type inventory,
constructor plan and parent signature. It uses
[Standard's declaration lookup](../../../Silmaril/Logic/Lem/Standard/Variant/Imports.lean)
for single and simultaneous groups. `Published.origin` ties the
checked allocation to the parsed declaration at its lexical path.
The checker requires a unique layout and the ordinary flat output
names from the recorded module, type and value renames. It resolves
active type representations, sorts and function representations in the
saved job scopes. A reserved subject cannot be introduced as fresh.
This profile accepts length-free regular variants. For an observed
spelling changed by collision avoidance, use the lower-level plan
checker and justify the correspondence separately.

The [linked laws](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Linked/Thms.lean)
distinguish two ways to use the group.

- `Introduction.covers` traces every route to its source constructor.
  `Published.expands` extends any parent with the linked carriers.
  `named_iff` preserves and reflects satisfaction for terms annotated
  by the constructor plan, at a ground substitution. In an independent
  interpretation it requires the standard carriers and the constructor
  laws `Implements`.
- `Published.operations` uses Standard's separate inclusion of unnamed
  pattern operations. `family_iff` covers sentences over this fragment
  at every assignment in the induced HOL4 family. `operation` identifies
  a specialized primitive in the linked runtime with one built from the
  named constructors and scrutinee-first case analysis. An independent
  case implementation must satisfy its constructor clauses. The selector
  built here takes the Core point on a miss. A guarded pattern only needs
  the selector on a hit.

[Primitive recursion](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Recursion/Thms.lean)
allows each branch to inspect the original fields as well as the
recursive results. The construction folds into pairs. Induction shows
that the first coordinate recovers the input, and fold uniqueness fixes
the second. `existsUnique` gives the simultaneous functions for the
qualified constructors, with an arbitrary result type per member.
`cases_unique` identifies a case function from its equations.
These are semantic results. They do not certify HOL4's datatype package
or generate a kernel derivation for an arbitrary declaration.

The [kernel regression](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Linked/Tests.lean)
checks a parsed constructor rename in a mutual group and in a single
recursive type. It also checks clashes with old types and constants.
To replay the [shared Grove example](../../../tests/lem/isabelle_variant/grove.lem)
and [client](../../../tests/lem/isabelle_variant/client.lem) with the two
pinned checkouts, run

```sh
LEM=/path/to/lem HOL=/path/to/HOL bash tests/hol4/regular.sh
```

The [replay](../../../tests/hol4/regular.sh) hashes and builds four
unchanged theory scripts, including the full Bool and Basic_classes output.
[`verifyGroveScript.sml`](../../../tests/hol4/verifyGroveScript.sml) matches
the polymorphic induction, recursion, case and client equations in both
directions, checking hypotheses and tags. Only empty tags and HOL4's
stored-theorem marker are accepted. The package's `tree_Axiom` is a
proved existence theorem. Its `Fork` clause reads
`t (Fork p) = fork p (t (FST p), MAP b (SND p))`.
The original product is one argument. `Link` takes two. From these
same clauses and the simultaneous induction theorem the replay proves
that any two solutions agree as functions. At `request x` it proves
that `fork` receives the original payload and the pair
`(tip x, [link GREATER (Tip x) (tip x); bud])`.

The [Lean test](../../../tests/hol4/Grove.lean) checks the seven live
schemes against the linked declarations, including the imported
`ternaryComparisons$ordering`. It checks the three typed client bodies
and the original ordering directives without evaluating logical
primitives. On success it proves the expanded recursion equation at `request x`,
both polymorphic lookup laws, and the value of a generated HOL4
definition composing two instances of `pick` in one table. Whole-file
acceptance is an executable regression. The two kernels check their
own proofs. Text emission and proof import remain outside the result.

### Indexed groups in the HOL4 family

An indexed constructor can change the member, the width vector and
the pointed type arguments at a child. For a Standard HOL link and a
realized indexed layout, [`Indexed.operations`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Defs.lean)
reads the definitions of the operations in their HOL4 rooms.
`operations_eq` identifies the **whole model** with the linked
pattern basis. It quantifies over all indices and assignments.
`ordinary` and `sized` compare the actual published source constructor
keys with this basis. The fresh constants used to interpret anonymous
operations in a room have no claim to those public names.

The [laws](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Thms.lean)
use the [shared coordinates](../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Thms.lean).
They support products, lists and earlier positive unary wrappers
admitted by the layout's `ready` proof.

- `induction` and `existsUnique` use the children at their own
  assignments. A simultaneous fold may return a different type at
  each instance. `selection_equation` gives a deep equality for
  open fields on a matching constructor.
- For an independent decomposition into tags and fields,
  `operations_iff` characterizes agreement by preservation of
  constructors under the carrier and field equivalences.
  `representable_iff` requires that folding the finite source shapes
  covers every value of that decomposition. This excludes extra values
  that would invalidate induction. The canonical view satisfies the
  condition. Missed selectors use the specified Core point.
- `component` identifies the models of any finite occurrence table.
  `judgment_iff` preserves and reflects arbitrary HOL4 judgments in
  those rooms. `linked_iff` applies to translated Lem sentences.
  These results concern the family of models. They neither declare
  infinitely many HOL4 types nor generate prover derivations.

The [Vine client](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Vine.lean)
re-links the [two literal files](../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Example.lean)
with the HOL selection. `Rise` moves from `vine w a` to
`knot (w+1) (bool * a)`, and `Back` has a list of `vine 2 bool`.
Lean checks the linked layout, the open equation `read (bud x) = x`,
the positive assertion and the refutation of `read fallen`.
The example shares the client computation proof by kernel conversion.

#### Indexed matches in admissible histories

Use [`Elimination`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Elimination/Thms.lean)
when a match tests a tag before projecting its fields. Choose a
realized layout and map its operation slots into a common model.
`Builds` requires each packed constructor to build the specified
finite node. `Laws` asks for two kinds of [open HOL4 equations](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Elimination/Defs.lean)
at every member, width vector and type assignment.

| Input | Required result |
| --- | --- |
| Test tag `c` on a node constructed with tag `a` | `a = c` |
| Project the payload on its own tag, with at least one field | The original payload |

Under `Builds`, `laws_iff` equates these obligations with correctness
of every guarded observation. A miss returns `none`. A nullary hit
returns the empty field tuple. `constructor_iff` checks a separate
curried symbol at its declared scheme by recovering the supplied
fields on every call. `child_lt` gives the strict decrease of node
count at every recursive position of a successful match.

For a target constructor algebra with a [decoder](../../../Silmaril/Logic/Lem/Datatype/Indexed/Coordinates/Image.lean)
that recovers every constructed node, `probe_iff` gives an equivalent
test. Matching after folding must produce exactly the observed fields
folded at each child's own assignment. This holds for the **image**
of the fold. Quantification over all target values requires surjectivity
at the instance in question. For arbitrary HOL4 sentences,
`image_iff` also requires the full datatype interpretation, including
updates and selector defaults. Guarded equations alone leave those
meanings open.

The [history laws](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Elimination/History.lean)
use the [whole-link compiler](lem-link-equations.md). Ordinary
definitions contribute equations. Datatype installations have separate
interpretation obligations. `history_iff` reduces the test over all
admissible target models to the permitted primitive tables, expanding
definitions along the chosen route. At an installation,
`installation_iff` needs only the previous model and fresh table
for prefixes that can complete the history. `expand` gives a
joint model from a permitted table implementing the datatype basis.
`linked_basis` recovers the Standard basis in any solution on the
same carriers that agrees on the primitive instances used by those
slots.

#### A polymorphic client over a closed recursive cycle

[Graft](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Uniform/Defs.lean)
checks the HOL selections of the [same two source batches](../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Indexed/Uniform/Links.lean).
The original calls use root width 2 and child width 3. The replacement
keeps the closed Boolean cycle for `Back` and puts two ordinary
polymorphic types above it. The linked `grow` and nested `fetch`
[commute with a bijection](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Uniform/Thms.lean)
on **all** trees, given any equivalence of parameter carriers. This
includes parameters with no decidable equality.

In [`Uniform.History`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Uniform/History.lean),
`rows` identifies both defining equations. `grow_at` and `fetch_at`
apply to independent solutions of the two histories with their
respective linked carriers. For each call,
[`Inputs`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Elimination/Inputs.lean)
compares only primitive occurrences in its expanded definition at
the actual type arguments. This sufficient condition compares whole
functions at those instances, including selector defaults. No client
agreement is an input. `equations` proves the open HOL4 equality
`fetch d (grow f x) = x` on both links. `equation_at` transfers
it when the input condition holds at every assignment.

The [countermodel](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Uniform/Countermodel.lean)
replaces unary Boolean predicates on width-2 `Vine.vine` with
constant false. Recomputing the definitions satisfies both equations
and preserves `grow` at all assignments. Now `fetch false (grow
false true)` returns `false`. `Countermodel.rejected` refutes the
positive `Rise` tag equation in this interpretation. `Uniform.joint`
exhibits a single model of the original history, constructor
obligation, match equations and client law.

```sh
lake build --wfail +Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.Countermodel
```

#### Finite ground declarations and native replay

The pinned Lem HOL printer [drops arguments of recursive type applications](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L2932-L2965).
Acceptance of that output does not establish that it describes the
indexed group. The [raw scheme checks](../../../tests/hol4/verifyRawScript.sml)
inspect the constants in the two accepted theories.

| Input | Pinned HOL4 result |
| --- | --- |
| Original Vine | Both members use the same two type parameters and no width. The Boolean cycle fits at `(bool, bool # bool)`. At `(num, bool # num)`, `Back` cannot take the required list of Boolean vines. |
| Indexed Grove | `Fork` uses `'a branch` where the source requests `('a list) branch`. Even the requested instance at `bool` fails type matching. |
| [Upstream mutual example](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem#L54-L59) | The theory fails with `UnequalLengths`. |

For a **finite** alternative, feed the [shared ground checker](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Check.lean)
an explicit set of closed instances. Every constructor edge must
stay inside the set, including edges under lists and products.
Recursive nominal wrappers are outside this checker. Re-link the
regular declaration and pass its [exact schema](../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Ground.lean)
to `Generated.published?`. This checks the theory, qualified routes,
fresh names, declaration and imports as for any other regular group.

The [HOL4 ground theorems](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Thms.lean)
connect the named constants to the original family.

- `installed` constructs an interpretation while retaining the indexed
  realization. For an independently supplied target, the source and
  ground layouts must be realized and the earlier nominal carriers
  must agree. Its typed constructors must implement the ground layout.
  A compatible parent can be extended by `Published.expands`.
- `constructor` commutes with the [specialization bijection](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Thms.lean).
  `transport_iff` identifies that bijection as the unique simultaneous
  solution of the rebuilding equations. `cases` applies to every
  original value at a selected site, given the case clauses.
- `kernel_iff` preserves and reflects sentences of the constructor
  signature in the sorted kernel at any ground substitution.
  `judgment_iff` compares the anonymous operations in the family,
  with the regular field default on a missed selector.

[Vine](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine.lean)
uses the [same requests, checked declaration bytes and client](../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Example.lean)
as the [Isabelle experiment](isabelle-hol.md#opt-in-finite-ground-specialization).
The first request is the linked input type of `Client.read`. The
other is `knot 3 (bool * bool)`. The original and specialized HOL
links agree on earlier heads. Lean constructs a single model of the
qualified `vine$Leaf`, `vine$Rise`, `vine$Load` and `vine$Back`
satisfying `kernel_iff` for all constructor sentences. It proves the
open client equation and the negative branch on any list in the
regular allocation. The [monomorphic constructor substitution](../../../Silmaril/Logic/Lem/Elaboration/Expression/Check.lean)
lets Lean reduce typed calls at the published schemes. The shallow
`Leaf`, `Rise`, `Load` and `Back` use the linked symbols.
`constructor_keys` matches their canonical keys to the four routes.

- `bud_eq` proves `bud x = Rise (false, Load (true, x))`.
- `fallen_eq` proves `fallen = Rise (true, Back [Leaf true])`.
- `returned_eq` identifies the shared regular construction with
  `Rise (b, Back xs)`. For any flag and list, `reader_back` proves
  that the room definition of `read` returns false there.
- `miss_eq` connects the named assertion to the linked `read` and
  `fallen`. `hit_valid` and `miss_invalid` prove both assertion
  outcomes in the HOL4 family.

The same two linked claims also have **qualified** translations.
`Vine.Named.positive` and `negative` use
[`Mapping.checkClaim`](../../../Silmaril/Logic/HOL4/FromLem/Mapping/Source.lean)
on the actual terms. `Named.interpretable` supplies one standard
interpretation of the four constructors and the three client names.
`Named.outcomes` proves both kernel judgments in any such model.
Its constructor laws also discharge `Ground.kernel_iff` at every
selected instance.

The [model construction](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Generated/Linked/Client.lean)
applies to any published regular group. `Published.withClient`
assumes separated type names. It chooses the interpretations of
visible client symbols from the linked runtime, then expands the
model to include the fresh constructors. This is an order of
model construction. The source still declares the datatype first.
In an independently supplied expansion, `Published.client_iff`
requires standard carriers and agreement at the actual occurrences
of the claim. A check of names and types alone cannot establish this
agreement or certify an external primitive.

#### Checking client equations in an independent model

[Ground.Client](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Thms.lean)
uses Lem's [paired typed programs](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Thms.lean).
`holds_iff` and `equation_iff` transport Boolean assertions and
equality at arbitrary result types between HOL4 families. The
context equivalence covers all inputs, including functions and
lists. The programs carry a commuting evaluation proof. Lem provides
compositional constructors for this proof, including guarded
patterns and [published constructors](../../../Silmaril/Logic/Lem/Standard/Variant/Indexed/Client.lean).
Ground clients may refer to selected instances in an indexed model.
The finite plan still determines which declarations have regular syntax.

To compare a qualified target with the original induced sorted judgment,
use `checked_iff` with the following evidence.

1. Supply the target link and the map from its symbols to the linked
   specialization. Erasure of both operands must recover the
   specialized terms of the paired programs.
2. [Check each proposed definition](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Defs.lean)
   with `check?`. It checks the generated name, the type of the
   closed body, the identity of the source slot and the instantiated
   body at `World.bodyAt`. The existing beta comparison uses all
   type arguments. It can decline an opaque symbol or an equivalent
   expression outside its syntax profile. The check never compares
   semantic values or evaluates a polymorphic function.
3. Run the [common dependency checker](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Chain/Thms.lean)
   on `Row.step` in dependency order. For an independent sorted model,
   supply standard type interpretations, agreement on initial
   instances and satisfaction of the rows' defining equations.
   Keep the client names out of the initial table. The checker treats
   any entry there as an explicit premise.

`equations_iff` derives agreement on the declared and requested
instances and proves the converse. `Row.rebound` turns a matched
original body and a checked specialized row into paired global calls
usable under binders. Given agreement on the dependencies,
`Row.rebound_iff` equates satisfaction of the defining equation
with the original instance's value at the qualified name. The
[polymorphic iteration example](../../../tests/hol4/Rebind.lean)
specializes `twice` to Boolean functions and links `four` through two
uses of `bits`. The initial table is empty. Reversing the rows fails.

For Vine, [the table](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Table.lean)
separates the following names.

| Declarations | Role |
| --- | --- |
| Four constructors in `vine` | Implementation follows from the published group laws |
| `client$bud`, `client$read`, `client$fallen` | Checked [defining equations](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Equations.lean) |
| `pair$,`, `pair$SND`, `bool$COND`, `list$CONS`, `list$NIL` | Seven library instances with explicit interpretation obligations |
| `verifyVine$isRise`, `isLoad`, `riseArg`, `loadArg` | Four verification helpers for anonymous pattern slots, defined in the test theory |

`Table.separate` rules out all three clients as initial imports.
Given standard carriers, the constructor clauses and the eleven
primitive instance contracts,
[`Named.joint_iff`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Independent.lean)
shows that the three equations are equivalent to `Published.Joint`
in the restriction of the **same** sorted model. The three client
declarations are monomorphic, so this covers the whole visible client
signature. `checked_outcomes` derives both signs there.
`consistent` constructs a witness for a separated background
vocabulary with two fresh type names. The construction does not
claim that a pre-existing library interpretation has these values.

The [higher-order example](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/HigherOrder.lean)
pairs actual calls to `read` and `bud` by the two linked readback
laws. It proves `read (bud (f xs)) = f xs` for every list of the
selected carrier and every Boolean function on that list. The original
and specialized carriers are related by the common ground plan.
This example pairs the composite call. An arbitrary pair of functions
on the two carriers still needs a commuting body proof.

#### Determining a reader from constructor equations

An independent model can implement the pattern match differently.
To avoid any obligation on tests or selectors, use
[`Client.Probe`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Defs.lean)
for the instance to be determined. Each probe is a typed, closed
function of a candidate implementation, together with a closed
expected result. `branch` applies the function to the qualified
instance and compares the result by HOL equality. A function-valued
result lets one equation quantify over arbitrary inputs.

Prove `Probe.Determines` in the source interpretation. The linked
instance must solve every equation, and the tests together must
distinguish any two candidates. `Probe.agrees_iff` then equates
satisfaction of the sorted equations with agreement on this instance.
`Probe.step` and `Row.step` use the same dependency checker. Any
globals in the tests or expected results count as dependencies.
Separating the candidates is a proof obligation. A finite list of
sample evaluations need not distinguish functions on an infinite type.

The [Vine clauses](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Cases/Defs.lean)
use the following complete partition.

| Input to `client$read` | Result |
| --- | --- |
| `vine$Leaf b` | `false` |
| `vine$Rise (b, vine$Load (c, x))` | `x` |
| `vine$Rise (b, vine$Back xs)` | `false` |

`Cases.determines` proves exhaustiveness from the regular allocation
and computes the linked reader on each branch, including every list
`xs`. Dropping the middle equation admits the constant false function
(`Cases.incomplete`). `Cases.separate` excludes the clients and
verification helpers from the initial names.

With standard carriers and the four constructor implementations,
[`Named.cases_iff`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Cases/Thms.lean)
needs agreement only on two instances of `pair$,`, `list$CONS` and
`list$NIL`. The equations for `bud` and `fallen` plus the three
reader clauses are equivalent to the same joint model condition.
`Named.cases_outcomes` and `Cases.higher_order` give both signs
and the list law. `Cases.value` gives the whole value at any of the
three names. `Client.lookup_value` can use a second lookup at the
same key from a certificate of a paired monomorphic definition.
Transport the resulting equality along the certificate's carrier
equivalence. `Named.cases_consistent` supplies a witness for
a separated library with the two fresh type names.

#### Generating and checking a specialized client

Use the [Core translator](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Translate.lean)
to build the specialized operand from the original linked syntax.
Variables, Booleans, lambdas, applications and registered references
are supported. A shape specifies a carrier equivalence for each site
and extends it through products, lists and functions. A binding for
a reference needs a proof about the whole instantiated value.
An unknown reference or binder type can stop translation.

The [HOL4 adapter](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Saved.lean)
connects this syntax to an independent sorted model.

1. For monomorphic definitions, run
   [`checkSaved?`](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Saved.lean)
   at the same qualified key in the two worlds. It requires both
   saved bodies, the expected types and exact generated syntax.
   A certificate can then supply a binding for later translations.
   `Client.map_published` identifies the target slot by lookup.
   `Client.saved_iff` equates its implementation contract with
   having the original symbol's value in the specialized carrier.
2. For a translated open operand, `Client.operand?` checks the
   shape and resolved target syntax. `Client.of_translation` requires
   that erasing the original typed operand and mapping the erased
   HOL4 slots into the destination world recover the two checked trees.
3. Discharge the used instances with the dependency checker.
   `Client.value` gives the value at corresponding inputs.
   `Client.elaborates_iff` transports the universally closed equality
   of two operands, using any checked mixture of definitions and
   determining clauses.

The [Vine example](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Saved.lean)
uses the HOL selection on both sides. Its four constructor bindings
identify sized adapter introductions on the original side and published
ground symbols on the specialized side. The other bindings are two
pairs, `CONS` and `NIL`. `Saved.generated` identifies the output
of translating the actual saved bodies of `bud` and `fallen`.
With standard carriers and those eight instance contracts,
`Saved.values_iff` shows that the two sorted defining equations
are necessary and sufficient for the **original** values of both
qualified symbols. `Saved.slice` checks that the reader clauses drop
out of the dependency schedule for these names.

The [observer example](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Saved/Observer.lean)
then generates both operands of

```text
∀ f : vine2 → bool, f (bud true) = f fallen
```

`Observer.matched` rejects both crossed proposals despite their
matching types. The observer is a free function input.
`Observer.witness` transports the original indexed reader and obtains
`true` on the left and `false` on the right.
`Observer.signed` proves the closed comparison equal to false
in the independent model. No equation for the target reader is
needed. `Saved.of_cases` and `Named.cases_consistent` supply a model
that also satisfies the exhaustive reader clauses.

The observer comparison is a constructed test over the two linked
declarations. The original client's assertions are `hit` and `miss`.
The eight bindings above omit pattern tests and selectors, so
`checkSaved?` declines the guarded `read` body with this table
(`Saved.missing_reader`). Successful syntax checks require neither
enumeration of a carrier nor evaluation of an arbitrary function.

#### Translating the reader and the actual assertions

The [reader](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Vine/Saved/Reader.lean)
uses the shared [guard checker](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Guard/Thms.lean).
Register the two tags, their payloads and the two second projections
using the field coordinates of the published group. The translator
tracks whether the exact argument of a selector passed its tag test.
It can also check a selector in an unreachable branch. The payload
contract applies only on a hit.

`Reader.generated` identifies the saved specialized body with the
translation of the actual indexed reader. In an independent HOL4
model, `Reader.clauses_iff` equates the three sorted pattern clauses
with the **whole original function** at `client$read`, transported
through the carrier equivalence. This result needs standard carriers,
the four constructors and two pair instances. The observer proof
above can leave the target reader unconstrained.

Register the three saved clients to translate the actual linked
assertions. `Reader.claims` compares their complete syntax in the
two HOL selections. `Reader.transfer` preserves and reflects the
original family judgment in the same independent sorted model.
The premises are the five client equations and eight imports of
`Named.cases_iff`. `Reader.holds` derives the signs from the
**indexed** evaluations. Both crossed claims and a well-typed mutation
omitting the inner tag are rejected. HOL4 proves the guarded
computation for every selector satisfying the `Load` equation.
A selector returning `(true, true)` on a miss satisfies that equation
but changes the result on `fallen` if the guard is dropped.

The [general claim results](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/Ground/Client/Claims.lean)
take a typed pairing and a checked annotation of the destination.
`Client.claim_value` and `claim_iff` require agreement only at the
annotation's uses. `Client.instance_iff` also accepts a
[saved scheme instance](../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Check/Instance.lean)
with its ordered type arguments and a monomorphic destination at the
same key. The [iteration test](../../../tests/hol4/Rebind.lean)
checks a polymorphic `Iterate.bits` at `bool` and derives its value
at `iterate$bits` from one equation, with no imported constants.
Missing and wrong type arguments fail. Other instances still need
their own checks.

#### Replaying the indexed and ground examples

```sh
LEM=/path/to/lem HOL=/path/to/HOL bash tests/hol4/indexed.sh
```

The [replay](../../../tests/hol4/indexed.sh) runs the
[shared driver](../../../tests/lem/isabelle_indexed/Check.lean) without
requiring an Isabelle installation. It checks source mutations, open
plans and both assertion outcomes. For the raw groups it emits only
the declarations. Separate 90-second trials of Lem on the original
Vine and Graft clients produced no client script. The
[conversion of internal types](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast.ml#L2518-L2549)
returns a wildcard for a numeric argument. The [HOL printer](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1415-L1420)
retries on the same type. The ground declarations have no width arguments.

For the ground plan, the replay hashes and builds the unmodified
Vine, Client, Garden and Sprout scripts.
[HOL4](../../../tests/hol4/verifyVineScript.sml) checks exact
case, simultaneous induction, recursion and client equations. It
proves uniqueness from the same four recursion clauses, expands the
recursor at `fallen` and proves both `read (bud T)` and
`~read fallen`. [Lean](../../../tests/hol4/Vine.lean) checks the seven
live qualified schemes against a table proved equal to both the
linked declarations and the entries in the joint signature.

The check theory also proves the three proposed function or value
equations, the closed higher-order law and the three reader clauses
from the emitted definitions. HOL4 proves that the clauses uniquely
determine the reader. It refutes the observer comparison by
instantiating the function with `client$read` and exports the
closed equality to false. It also records the two actual assertion
bodies equal to their respective Boolean values.
[The comparison](../../../tests/hol4/Equations.lean) checks the complete
conclusions of those ten theorems, including the signs,
qualified names, ground types and binder indices, against the
serialized Lean terms. It rejects unsupported fields. HOL4 proves
that flipping the outer flag in `bud` preserves the observed Boolean
but changes the constructed value. Lean rejects that body, a missing
constructor import and a missing client equation.

As additional native checks, HOL4 matches the definitions in
[Garden](../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Saved.lean)
and the ground [Sprout](../../../Silmaril/Logic/Lem/ToIsabelle/Variant/Ground/Sprout.lean).
It distinguishes `plant` from `swap` for every input and verifies both
branches of `pick`, including `pick false (tip true)`. These four
additional symbols are outside Vine's seven-name joint interpretation
and the ten-statement comparison.

For polymorphic Graft, [the native check](../../../tests/hol4/verifyGraftScript.sml)
uses unchanged output from the regular replacement. Lem allocates
`layers$Leaf0`, `Rise0`, `Load0` and `Back0` alongside the unsuffixed
cycle constructors. HOL4 matches both case theorems and both
definitions, rejects a Boolean-only specialization, and proves
the round trip and the three clauses that uniquely determine the
reader. These statements are checked inside HOL4. The ten ground
statements compared across kernels exclude Graft. The generic
indexed laws above require no finite plan, but supply no algorithm
for synthesizing regular declarations for arbitrary indexed groups.

The general checker is executable. Lean checks the concrete linker
certificates by kernel reduction. The test also runs the saved-body
translators and the matched and crossed assertion and observer checks before
comparing first-order native syntax. The body comparison in
`Named.joint_iff` needs selector contracts even on missed tags.
The guarded native equations do not identify arbitrary defaults.
`Named.cases_iff` eliminates these helpers altogether.
Each kernel checks its own proofs. The replay neither imports
proofs nor certifies the printer or automatic rewriting of source files.

#### Recursion through a full set

[Manual display 48](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/typeclasses.md#L46-L51)
passes Lem. The unmodified output requests `Node of ('a # tree) set`.
HOL4 [rejects the recursive operator](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/datatype/Datatype.sml#L741-L748).
The [native proof](../../../tests/hol4/verifyFullSetScript.sml)
rules out even an injective constructor from the full predicate space
on label–tree pairs into trees. Under injectivity the diagonal predicate
at `(ARB, node d)` would hold exactly when it fails. HOL types are
inhabited. The [source obstruction](../../../Silmaril/Logic/Lem/Datatype/Source/FullSet/Thms.lean)
uses the same nonempty label hypothesis.
[`FullSet.rejected`](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Indexed/FullSet.lean)
transports the recognized field to a negative sentence in the sorted
HOL kernel for standard carriers interpreting Lem's full sets.
`FullSet.predicate` states it directly for the product-to-Boolean
function space, without assuming any nominal set interpretation.
The sentence quantifies over functions in the empty constant signature.
Restricting the field to finite subsets changes the problem.

```sh
lake build --wfail +Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.FullSet
LEM=/path/to/lem HOL=/path/to/HOL bash tests/hol4/full-set.sh
```

The [replay](../../../tests/hol4/full-set.sh) checks the source and
output hashes, the specific diagnostic and the separate polymorphic
theorem with the [same statement and tag checks](../../../tests/hol4/CheckedGoals.sml)
as the regular group. Display 48 yields no datatype declaration.

### Recursion on the generated Peano type

[Lem's `indreln2.lem`][indreln2] contains `type nat = Z | S of nat`.
The [HOL backend][backend] emits `Hol_datatype`. It chooses `S0`
automatically, with no rename directive. The [example plan](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Peano/Defs.lean)
records this observed spelling and marks both routes as generated.
The operator `indreln2$nat` is distinct from `num$num`.
[The source checks](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Peano/Source.lean)
parse just the datatype declaration, identify its complete Lem schema and
check that the resulting signature and routes are the expected ones.
`translate_zero` and `translate_succ` identify the explicit translations
from the existing Lem relation example with the typed terms for
`indreln2$Z` and `indreln2$S0`.

[HOL4's package][datatype] saves injectivity, distinctness, induction and
a recursion theorem named `nat_Axiom`. In the full models used here,
[the three former sentences imply the last](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Peano/Thms.lean).

- `holds_iff` interprets the three sentences. Induction over Boolean
  predicates gives induction over Lean propositions because the model
  contains all functions. `iso` proves the constructor enumeration is
  bijective.
- `unique` proves unique existence of a function satisfying
  `h Z = a` and `h (S0 n) = f n (h n)`. The step sees the predecessor
  as well as the recursive result. `recursion_entails` and `recursion_lower`
  conclude the typed existential sentence at each result type in both
  target rooms. `selected` gives the equations for a term using Hilbert
  choice. There is no additional declared recursor name.
- `group_realized` witnesses the laws on the checked tree interpretation.
  `realized` witnesses them separately on the exact nominal `Nat`
  interpretation of Lem's addition and multiplication examples.
  `available` proves that the required separated names exist.

[The executable checks and computation](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Peano/Examples.lean)
reject occupied keys and invalid origins, honor an explicit rename and
prove that the selected doubling function maps two to four. In the
[backend replay below](#replaying-the-backend-example), specialize
`nat_Axiom` with `Z` and `λn r. S0 (S0 r)`, use `SELECT_RULE`, then
rewrite with the two clauses. Extensionality and `nat_induction`
prove uniqueness even for steps using both arguments.

```sh
lake build --wfail Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Examples \
  Silmaril.Logic.HOL4.FromLem.Datatype.Linked
```

## Inductive predicates

The [positive-block translation](../../../Silmaril/Logic/HOL4/FromLem/Indreln/Thms.lean)
uses Lem's [existing elimination of rules](../../../Silmaril/Logic/Lem/Indreln/Compile/Defs.lean).
The closed body quantifies over families of predicates closed under the rules.
`Positive.declaration` translates it and introduces a fresh HOL4 constant
using [Family.define](../../../Silmaril/Logic/HOL4/FromLem/Family/Definition.lean).

`equation_value` applies in any model satisfying the defining equation
whose reduct is the induced parent. This parent interprets the earlier
symbols by the supplied Lem model, the data operations by their standard
definitions and quantification over full carriers. The canonical expansion
satisfies both premises. Reading its constants yields the simultaneous
least relations, their unfolding equation and equivalence with finite
ground derivations. `previous` identifies each value with the symbol
seen by subsequent Lem blocks.

The [Peano example](../../../Silmaril/Logic/HOL4/FromLem/Indreln/Examples.lean)
proves `plus a b c ↔ a + b = c` and `times a b c ↔ a * b = c` after
reading their Boolean results. It derives the successor equation involving
both generated predicates. Members have separate specialized signatures
and share their source interpretation. These are semantic laws of
generated definitions. They do not certify the implementation of
[`Hol_reln`][backend], datatype construction or arbitrary recursive equations.
[For a parsed and linked block](../../../Silmaril/Logic/HOL4/FromLem/Indreln/Source.lean),
`Positive.check_iff` identifies true tuples of the generated HOL4 predicate
with the existence of an accepted Lem witness, given tuple equality.
`linked_value` identifies the canonical source key and its value.
`representation_iff` characterizes the obligation for a named relation by
comparing its interpretation with the generated predicate at that instance.
See also the [certified function-group bridge](lem-recursion.md).

## Replaying the backend example

[Lem at `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`][lem] writes
[`new_theory` and `export_theory` scripts][scripts] using
[`Define` for ordinary definitions][backend].
[The library mapping][flip] selects `combin$C`, whose [`C_DEF`][combin]
permutes its last two arguments. In Lean, `Examples.law_entails` and
`kernel_law_entails` retain precisely the local and imported equations
at the instance in question. `switch_models` witnesses them simultaneously.
The regression includes `list$list bool`, repeated type arguments, binder
shadowing, distinct declarations sharing a basename and a kernel beta proof.

For an independent implementation check, use fresh checkouts of both pins
outside this repository. Set `HOL` and `LEM` to their absolute paths.
The replay uses Poly/ML 5.9.2 and OCaml 5.3.0 with ocamlbuild, findlib, num
and zarith. Run the following in an empty directory.

```sh
set -eu
(cd "$HOL" && poly --script tools/smart-configure.sml && bin/build)
make -C "$LEM" bin/lem
export LEMLIB="$LEM/library"
cat > switch.lem <<'LEM'
open import Function
val swap_args : forall 'a 'b 'c. ('a -> 'b -> 'c) -> 'b -> 'a -> 'c
let swap_args f = flip f
LEM
"$LEM/bin/lem" -hol switch.lem
echo '94f05a9f247be043e7b80eb384001489702ae95f9772ba0cb68441cda6b4694a  switchScript.sml' | sha256sum -c -
dest="$PWD"
(cd "$LEMLIB" && "$LEM/bin/lem" -hol -outdir "$dest" -auxiliary_level none bool.lem basic_classes.lem function.lem)
cat > verifyScript.sml <<'SML'
open HolKernel Parse boolLib bossLib switchTheory
val _ = new_theory "verify"
fun check (ty,thy,name,arity) =
  let val {Thy,Tyop,Args} = Type.dest_thy_type ty
  in if (Thy, Tyop, length Args) = (thy,name,arity) then ()
     else raise Fail ("unexpected constructor: " ^ Thy ^ "$" ^ Tyop) end
val _ = List.app check [(``:num``, "num", "num", 0), (``:bool list``, "list", "list", 1),
                        (``:bool # num``, "pair", "prod", 2)]
val swapped = prove(
  ``!(f:'a -> 'b -> 'c) (x:'b) (y:'a). switch$swap_args f x y = f y x``,
  REPEAT GEN_TAC THEN PURE_REWRITE_TAC [swap_args_def, combinTheory.C_DEF]
  THEN BETA_TAC THEN REFL_TAC)
val _ = if null (hyp swapped) andalso
           (Tag.isEmpty (Thm.tag swapped) orelse Tag.isDisk (Thm.tag swapped))
        then () else raise Fail "unexpected hypotheses or tags"
val _ = export_theory()
SML
"$HOL/bin/Holmake" -I "$HOL/src/sort" verifyTheory.uo
```

This check allows HOL4's [`DISK_THM` tag][tag] for imported theorems. The
Lean proof identifies the translation of a manually linked Lem body with
a hand-transcribed lambda closure of the script equation. It does not parse
the script, consume HOL4 theorem files or establish implementation fidelity.

To also check the renamed theory, append
`declare {hol} rename function swap_args = reverse_args` to the Lem input,
replace `swap_args` with `reverse_args` in the verification script and
use the generated script SHA-256
`bf8b82403641d80cd4ba6e38ffd71c8575e112a8c17e17e05b274f094bd99132`.
For the relation example use [the upstream clauses][indreln2] with just
the first import changed from `Pervasives_extra` to `Bool`. The resulting
`indreln2Script.sml` has SHA-256
`3b0702e1f2504cc91e4e5538cc94bcebd1e60d43a43ef6561244c853ab901aae`.
HOL4 names the successor `S0`. Rewriting the left side with `mul_cases`
and simplifying with `nat_11` and `nat_distinct` proves the same successor
law as `times_succ`. These script checks are independent of the Lean proofs.

## Remaining obligations

The linked input must account for imported symbols and target renamings.
A full frontend must validate identifier syntax, free-variable identity by
name **and type**, ancestry and instances. This increment omits HOL4 closures,
primitive implication, general specifications, polymorphic subset definitions, HOL4 datatype package execution,
general recursion, the implementation of inductive packages, oracle tags and proof-trace replay.
Lem can emit `Hol_defn` and [auxiliary termination stubs containing
`cheat`][termination]. Such output discharges no obligation here.
Termination, datatype laws, type nonemptiness and any library axioms require
separate evidence before using their equations.

[hol]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[types]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Type.sml#L83-L136
[terms]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L411-L475
[kernel]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/KernelTypes.sml#L4-L21
[bind]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L751-L760
[min]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/0/Term.sml#L74-L97
[bool]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/bool/boolScript.sml#L73-L118
[theory]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/postkernel/Theory.sml#L1515-L1538
[spec]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/thm/std-thm.ML#L1426-L1461
[combin]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/combin/combinScript.sml#L23-L27
[tag]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/prekernel/Tag.sml#L26-L41
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[scripts]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/process_file.ml#L205-L237
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1249-L1298
[flip]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L64-L69
[termination]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3072-L3086
[nat]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L112-L128
[num]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/num/theories/numScript.sml#L60
[list]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L67
[pair]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/pairScript.sml#L42-L58
[renames]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/rename_top_level.ml#L118-L180
[indreln2]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln2.lem
[tyrule]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/thm/std-thm.ML#L1346-L1376
[bij]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/1/Drule.sml#L2260-L2315
[one]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/oneScript.sml#L38-L94
[maybe]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L32
[maybecase]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L83-L91
[option]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/optionScript.sml#L20-L123
[optioncase]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/optionSyntax.sml#L35-L68
[datatype]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/datatype/Datatype.sml#L530-L581
[eqclass]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L78
[eqpair]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L313-L326
[eqdefaults]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L166-L195
[pairlaws]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/pairScript.sml#L78-L163
[lem-not]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem#L15-L21
[eqmethods]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L22-L25
[hol-not]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/bool/boolScript.sml#L116-L122
[lem-ordering]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L130
[hol-ordering]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/sort/ternaryComparisonsScript.sml#L3
