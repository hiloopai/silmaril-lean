# Lem options, sums and function libraries

Use [Structural.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Thms.lean).
Names below are relative to `Silmaril.Logic.Lem.Library.Structural`.
The [Lem pin][pin] fixes the declarations and representations. The component
uses the [shared datatype allocator](lem-datatypes.md). It introduces no
new datatype evaluator or type table.

* `findGroup p Maybe.schema` and `findGroup p Either.schema` check the
  entire allocated group, including the qualified name, tag order, type
  parameters, payloads and surrounding type table. For a successful
  result `g`, use `Maybe.view g.property δ` or `Either.view g.property δ`.
  The two inverse laws follow from the generated tests, selectors and
  exhaustive decomposition. Payloads can themselves be functions.
* `Maybe.results` supplies this interpretation to relation generation
  when the source declares its own nominal option. It also needs the
  interpretation of unit.
* Compose `adapter target p` before the generic directive component via
  `Adapter.combine`. Its only jobs are selected external sites.
  `retains` proves they leave the frame unchanged and publish metadata.
  The check uses scoped resolution, the type or term scheme, spelling
  and the exact case-argument permutation. The core linker still checks
  each original definition. These sites are obligations about the
  foreign theory or printer. They certify no replacement equation.
  Ordinary [Function tokens](lem-directives.md) use the existing
  typed directive rules.

## Two meanings of THE

[Function_extra.THE][the] takes a predicate and returns a nominal option.
Use `Description.adapter target p` in a logical link. It accepts only
the exact scoped specification with an allocated Maybe variant.
`Description.spec` and `missing` prove its full-space semantics using
mathematical equality. Exactly one witness gives Just. No witnesses or
multiple witnesses give Nothing. `Description.installed` transports
the meaning to the final world if no other policy can install at that
site. There is no executable search of arbitrary function spaces.

[Description.adapterWith](../../../Silmaril/Logic/Lem/Library/Structural/Logical.lean)
takes an `Operator` certified equal to the classical `unique` function.
Use `full` for the canonical operator. A checker can carry the operator
without evaluating predicates. `frame_eq` proves equality of the entire
installed frame with that of the classical adapter. The optional generic
model for other type tables defaults to the carrier point. It has no
effect on the designated runtime. `realizedWith` identifies the
installed meaning there.

[FunctionExtra](../../../Silmaril/Logic/Lem/Library/Structural/FunctionExtra.lean)
links the actual specification, imports and printer sites, with the
nominal Maybe declaration and four module headers as dependencies.
`Description.Source.ref h t ht` is the named export under either
prover selection. The adapter compares ordered field lists and uses
the shared external scheme comparison. Both decisions test equality
of the entire dependent structures. This permits kernel replay even
when the vectors agree only extensionally.

`Description.Source.equation` identifies the export with `meaning`.
`spec` and `missing` specialize the two laws above. `empty` covers the
constant-false predicate and `multiple` covers any two distinct witnesses. They use
`Maybe.Source.check.law` or any realization of that same schema.
`isabelle_eval` evaluates the
[checked Isabelle/HOL term](../../../Silmaril/Logic/Lem/ToIsabelle/Maybe.lean)
at this export. It requires an injected carrier, a typed operand
denoting a predicate that agrees on the image, and every witness to
lie in that image. An extra witness can turn Just into Nothing.
The original polymorphic `THE_spec` claim is not part of this link.

The interpretation follows [Isabelle's The_opt][theopt]. The HOL printer
spells this `$THE`. At the [HOL4 pin][holthe], `option$THE` takes an
option and returns its payload. It cannot implement that predicate
scheme. The separate HOL4 `some` tests existence, which also differs
on multiple solutions. A well-typed alternative in HOL4 is
`some z. p z /\ !y. p y ==> z = y`.

[Description.HOL4.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Description/HOL4/Thms.lean)
uses the existing named option signature. The following names are
relative to `HOL4.FromLem.Datatype.Maybe`.

* `descriptionT` expands [some_def][holsome] and [COND_DEF][holcond]
  into equality and Hilbert choice. `parsed_description` identifies
  its value with the parsed export, mapping the option result through
  the two target constructors. It uses the full target payload carrier
  and an allocated source group. It needs no case equation.
* `description_iff` proves the specification at every predicate and
  payload exactly when SOME is injective and distinct from NONE.
  Singleton and empty predicates force the two conditions.
  `description_lower` gives the entailment in sorted HOL.
  `description_model` and `available` witness the constructor laws
  simultaneously at every type.
* The HOL4 kernel also proves the filtered choice law and distinguishes
  it from ordinary lifted choice on the constantly true Boolean
  predicate. These separate checks leave the emitted `$THE` unchanged.

[Maybe_extra.fromJust][selector] uses the payload selector on Just.
Its Nothing branch calls `Assert_extra.failwith`. The [designated
runtime](../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean) returns
the carrier point. The HOL4 selector equation only determines the
Just case. Target code can also abort. Total equality of the two
functions would require agreement on the missing branch.

## Equations on the allocated variants

Import [Maybe.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Thms.lean)
or [Either.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Either/Thms.lean).
Each `Source.files` records the selected declaration lines at the pin.
`Source.dev h` links them under HOL selection. Under Isabelle selection
the same source branches underlie the case operators.

* `Source.profile` checks equality of the entire parsed group with
  the corresponding variant. `Structural.Source.shape_injective` proves
  that listing all names and ordered fields reflects group equality,
  including equality of functions indexed by field position.
* `Source.check.law` witnesses `h` using the allocator's own model.
  `Source.check.plan_law` identifies that instance with the original
  preparation. Other models must realize the same group over the
  allocator's preceding scalar table.
* `Source.cases_code` identifies the definition at its public scheme
  with the generated guards, payload selectors and fallback.
  `Source.rep h δ` is a bijection. `Source.cases_rep` gives the ordinary
  Option or Sum eliminator on every such input. Payload and result
  types can be function spaces. The missing-tag fallback is unreachable.
* `Maybe.Source.from_inline` proves the defaulting match agrees with
  `maybe d id`. `just_iff` and `nothing_iff` justify the Isabelle tag
  tests by equality to Nothing even when payload equality is undecidable.
  `Either.Source.isLeft_rep` and `isRight_rep` cover both inline tests.

[Maybe.Default.verify](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Default.lean)
checks the selected [fromMaybe inline][from] at the point of replacement.
Pass it to the directive linker as a fallback verifier. It expands
saved definitions once using the recursive checker's `savedRules`.
Here these are the local `maybe` and imported `Function.id`.
`verifyStored` then compares the expanded function with the saved
match, including its typed tag tests and payload selector. A successful
check supplies equality at every type assignment in that world.
The [regression](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/DefaultTests.lean)
uses the pinned definitions with a shorter import list. It checks both
function-valued options and rejects altered definitions or hidden names.

[Maybe.Tags.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Tags/Thms.lean)
links the [Isabelle tag directives][tags] together with their declarations,
the original `Bool.not` match and the full-predicate equality specification.
`Maybe.Source.Tags.sites` checks the two jobs and their order.
`Tags.original` compares the named functions with the HOL-selected
matches. `Tags.agrees` proves function equality with the two comparison
forms evaluated using the same world's named negation, equality and
Nothing. The group realization is witnessed by `Tags.check.law`.

The generic adapter accepts these two forms only as foreign sites.
It checks free names, constructor status, binder capture, operand order,
the presence of the preceding body and all referenced schemes.
It preserves the original functions and never installs a rewrite.
The proof applies to the linked slice. A different match or dependency
under the same name would need its own proof.

[Maybe.Selector](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Selector.lean)
links the original `fromJust` match and failure specification.
`Maybe.Source.Selector.selected` proves the designated runtime equation.
`completion_iff` gives the necessary and sufficient condition on the
missing value stated above. `witness` supplies a compatible model
and a Boolean example exhibits disagreement.

[Maybe.HOL4](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/HOL4.lean)
uses the [named HOL4 option interpretation](../../../Silmaril/Logic/HOL4/FromLem/Datatype/Maybe/Thms.lean).
`HOL4.FromLem.Datatype.Maybe.parsed_eliminator` identifies the native
term and the parsed function up to re-encoding the scrutinee.
It needs a standard interpretation, constructor agreement and both
case equations at the given types. The existing `available` and
`exists_model` supply these hypotheses. No new HOL4 axiom is required.

[Maybe.Operations.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Operations/Thms.lean)
links the original type, case, [map and bind][map-bind] declarations
together under either prover selection. `Maybe.Source.map_rep` and
`bind_rep` identify the exports with `Option.map` and `Option.bind`
under the bijections `rep` and `resultRep` at the two parameters.
The carrier hypothesis is the same as for `cases_rep`. The proof
uses inference uniqueness to recover the actual global instances
and identifies their meanings in the world preceding each definition.
The source functions have these equations independently of the four
printer tokens. The native replay below checks the backend equations
separately.

## Function and Tuple equations

The optional [Combinators](../../../Silmaril/Logic/Lem/Library/Structural/Combinators.lean)
and [Tuple](../../../Silmaril/Logic/Lem/Library/Structural/Tuple.lean)
imports expose the source texts, certified parses, links, named exports
and pointwise or function equations. They replay the original
[Function](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem)
and [Tuple](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem)
signature/body pairs separately. The default bodies use HOL selection.
The alternate inline `swap` uses Isabelle selection.

The equations hold for arbitrary pointed parameter carriers, including
higher-order arguments. `comb_token` and `flip_token` identify the call
order with the Core meanings supplied by the directive component.
`swap_agrees` compares the two definitions. `curry_agrees` and
`uncurry_agrees` compare the two libraries. Both inverse laws and
`fst_snd` follow. [Product](../../../Silmaril/Logic/Lem/Library/Structural/Product.lean)
transports these operations through any two coordinate embeddings to
the existing Isabelle/HOL product representation. Its projection laws
apply to represented pairs.

## Payload comparisons and structural equality

[Equality.Thms](../../../Silmaril/Logic/Lem/Library/Structural/Equality/Thms.lean)
links the exact [maybeEqualBy][meq] and [eitherEqualBy][eeq] matches.
In both `Maybe.Source` and `Either.Source`, `equal_rep` computes
every tag pair for arbitrary supplied methods. Pair inference recovers
the parameter vectors of both scrutinees. The proof identifies the
checked pair constructor by uniqueness of elaboration and uses the
world's data law to evaluate it. The generated guards and projections
then reduce by the representation laws above.

`structural_iff` proves that the parsed comparison recognizes
mathematical equality on the whole nominal carrier exactly when each
supplied payload method recognizes mathematical equality. Necessity
follows by restricting to Just, or separately to Left and Right.
`inline_iff` compares this function with the
[Basic_classes full-predicate interpretation](../../../Silmaril/Logic/Lem/Library/Basic/Operations.lean)
of `unsafe_structural_equality` used by both prover inlines.
It requires a sugar library and full quantification in the comparison
model. A method from an arbitrary Eq instance can violate the
condition. A constant-true method identifies Just false with Just true.
The result concerns the selected methods and the meanings of the two
bodies. It does not assume correct dictionary selection or certify the
emitted backend code.

## Checks

```sh
base=Silmaril.Logic.Lem.Library.Structural
make check CHECK_TARGETS="+$base.Tests +$base.Combinators +$base.Product +$base.Maybe.DefaultTests +$base.Maybe.HOL4 +$base.Maybe.Operations.Thms +$base.Maybe.Tags.Thms +$base.Maybe.Selector +$base.Equality.Thms +$base.Description.HOL4.Thms"
python3 tests/lem/structural.py --report /tmp/structural.json
```

The component test exercises two targets, actual matches and higher-order
clients. It rejects changed tag order, payloads, argument order, wrong
scope, duplicate sites and mistyped subjects. It tests small inputs.
It does not certify a link of the upstream library closure.

The [pinned replay](../../../tests/lem/structural.py) requires the
upstream OCaml build tools. An optional positional argument supplies a
local Git repository from which to fetch the same pin. The driver
compares the strings indexed by the parse certificates with the
specified original lines, including trailing whitespace.

For each of the six roots and each prover, the script checks emission
by upstream Lem. It takes the complete import closure from the printed
module environment and passes the original bytes to
`Standard.linkSources`. It reports whole links and their first errors
separately from passing slices. It does not run whole-file claims.
The executable default requires a separate interpretation for
full-predicate equality. The report records the first blocker even
when it occurs before that site.

The regression cases compare every returned assertion and its
qualified name, including the deliberately false observations.
They cover the ordinary equality instances, comparisons of functions
at a chosen input, higher-order map and bind, and both projections
of a partition with repeated elements. They reject an unqualified
name after a plain import. The three standalone clients also go through
the upstream compiler with the original dependencies. Other clients
run the upstream partition and natural-number assertions with their
own list and nat equality instances. These clients do not exercise
the omitted upstream instances. Isolated tests now require the remaining
assertions to link and return the expected answers, including the unused
lambda parameter in `bind_4` and all five `const` and `comb` assertions.

The [application tests](../../../Silmaril/Logic/Lem/Library/Structural/ApplicationTests.lean)
exercise these forms with smaller imported declarations.
`Classes.Adapter.hints` carries the same scoped type variables into
a simple lambda and its body. A result annotation can determine a
type parameter even when the lambda ignores its input. At a grouped
inline call such as `(const (2:nat)) true`, the expected result and
independently checked argument can constrain a partial application
which did not synthesize alone. The children must still check through
the original hooks. No dictionary, nominal type or numeric instance
is inferred by default.

### Ordered type arguments

In `either 'a 'b`, Left carries the first parameter and Right the
second. After specialization, the type read from the source and the
type computed for a constructor must agree even when the arguments
are different function spaces. Lean compares the entire function from
finite slot indices to types, including beneath a lambda binder.

[Core.nominalArgs](../../../Silmaril/Logic/Lem/Core/Arguments.lean)
builds that function one slot at a time.
`Core.Ty.subst` uses the same representation for two or more slots.
The empty and singleton cases keep their previous reductions.
`Core.nominalArgs_eq` and `Core.Ty.subst_named` prove agreement with
ordinary pointwise indexing at arbitrary arity.

For a type with no length arguments the generated constructors and
parsed length substitutions reduce to `Fin.elim0`, the function
in Core's ordinary option and sum signatures. The [datatype
tests](../../../Silmaril/Logic/Lem/Datatype/Tests.lean) check the
option result type of `THE` and of `Map.lookup` with distinct key
and value parameters. `Datatype.Adapter.anchor_eq` proves agreement
with the all-zero vector at every arity. Positive length arguments
and numeric erasure are unchanged.

The application tests above link the original sum eliminator with a
function on the left and a Boolean on the right. Lean checks the
qualified assertion names in the kernel. The evaluator checks that
the left branch returns true and the right branch returns false.
The [inference tests](../../../Silmaril/Logic/Lem/Inference/Tests.lean)
check a recovered permutation and a three-slot type. The
[Map tests](../../../Silmaril/Logic/Lem/Datatype/Adapter/LibraryTests.lean)
specialize the key and value to different types and reject a missing
argument. `Library.Collections.mapTy_eq` proves that the first slot
remains the key.

### Comparing option and sum orderings

The [ordering client](../../../tests/lem/library/structural/ordering.lem)
uses [boolCompare][bool-order], [maybeCompare][maybe-order] and
[either_setElemCompare][either-order] directly. The source restricts the
`SetType.setElemCompare` method to OCaml and Coq. The client checks
every tag pair, a sum containing an option of a function, and comparisons
between functions and Booleans in both directions.

```sh
python3 -B tests/lem/ordering.py --hol4 /path/to/HOL --isabelle --report ordering.json
```

Omit the two prover flags to run the pinned Lem compiler and Lean checks. The
[driver](../../../tests/lem/ordering.py) also accepts a local Lem mirror
as its first argument and fetches the same pinned commit. The native
prerequisites are [below](#checks-in-the-two-native-kernels). Each client and
target has a separate Lean replay. The default runs them sequentially.
Use `--jobs 2` or `--jobs 4` if memory permits several kernel checks at once.

| Check | What it establishes |
| --- | --- |
| [Lean kernel replay](../../../tests/lem/library/structural/Ordering.lean) | Both Standard selections link the original client with verbatim declaration slices. The three schemes have zero, two and four independent type parameters respectively. The 14 assertion names occur in the expected order. |
| [Sliced source values](../../../tests/lem/library/structural/OrderingCertificate.lean) | For both clients on both selections, Lean proves the exact source link, the ordered label list and all 14 values in the designated runtime. |
| [Typed readbacks](../../../tests/lem/library/structural/OrderingNative.lean) | With both prover flags, all 56 elaborated propositions decode to the corresponding linked terms. For a negative result the reader removes the outer negation from the proved theorem before comparing the proposition. |
| Executable profile with sliced imports | For each client, the cross-target checker accepts the three saved bodies and all 14 named obligations. All original assertions evaluate to true on each selection. Three altered assertions evaluate to false. |
| Mathematical profile with whole imports | The replay requires agreement of the three saved bodies and all 14 client obligations in both original and altered batches. It never evaluates claims with this profile. |
| HOL4 and Isabelle/HOL kernels | Each proves the 14 printed original propositions, 11 printed altered propositions and the negations of the other three. Each also proves all four heterogeneous equations for its printed Either operation and the two homogeneous equality criteria below. |

In the original, `compareAt` returns EQ for two functions that agree
at false and disagree at true. Sampling at true falsifies `coarse`.
Reversing the expected tag order falsifies `before`. Sampling the
function at false in the Boolean-to-function comparison falsifies
`hetero_right`. For a homogeneous option comparator, EQ recognizes
equality exactly when the payload comparator does. For a homogeneous
sum comparator this requires, and follows from, the same property of
**both** payload comparators. The native proofs quantify over arbitrary
payload methods. They make no assumption of a total order.

[`Compound.savedPair?`](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Check.lean)
compares the saved typed bodies at a canonical key. Success certifies
both lookups and equal runtimes at the entire scheme. The comparison
uses injectivity of typed term erasure after renaming matched symbols.
It does not resolve aliases or replay final instance choices.
`patternPair` supplies the literal tests from the linked pattern rules.
The [kernel regression](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Tests.lean)
checks missing tests, a missing key and a changed target body. It proves
one claim and refutes another. [`Aligned.targets`](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Thms.lean)
transfers validity between the [registered HOL4 and Isabelle/HOL development](../../../Silmaril/LogicGraph/Consequence/Lem/Development/Defs.lean)
interpretations. Agreement alone allows both claims to be false.

[`Sums.saved?`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Defs.lean)
requires the final world's saved body at the canonical key, the four-parameter
scheme and agreement after beta contraction. The [constructor laws](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Thms.lean)
use the published injections and ordering constructors for any assignment
of four pointed carriers. Given `f : A → B → ordering` and
`g : C → D → ordering`, the arguments have types `A + C` and `B + D`.

| First argument | Second argument | Result |
| --- | --- | --- |
| `Left a` | `Left b` | `f a b` |
| `Right c` | `Right d` | `g c d` |
| `Left a` | `Right d` | `LT` |
| `Right c` | `Left b` | `GT` |

The injections together are bijective, so these equations determine the
whole operation. `instance_iff` characterizes agreement in another model
on the same carriers at each substitution. The
[option equations](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/OptionCompare/Thms.lean)
also allow different payload types. The [client proof](../../../tests/lem/library/structural/OrderingValues.lean)
reduces the seven scalar results and applies the constructor and tag-test
laws. The original yields 14 true values per selection. The altered
client yields 11 true and three false per selection.

The [readback table](../../../tests/lem/library/structural/OrderingReadback.lean)
supplies explicit qualified names and ground instances from each claim.
The native readers accept only HOL4's `sum$sum` and Isabelle's
`Sum_Type.sum` with two arguments. Lean checks the header, types, ordered
applications and symbol identities, including phantom arguments.
In the designated runtime the result follows immediately. For another
interpretation, `observed` requires agreement on the instances used by
the term. For the sum comparator, its four equations suffice when the
injections and LT/GT are aligned. No law about an independent model
follows merely from a successful native proof.

The native replay takes the assertion texts from Lem's auxiliary output.
Isabelle uses the printed ordering datatype and three comparison
functions in reduced import contexts. HOL4 builds the emitted library
scripts after dropping the unused List import from Either. Both retain
the printed client definitions and audit the resulting theorems.
The polymorphic equations are proved in each prover. Lean reads back the
ground propositions and the specialized equations described below. This does not certify the printers, the ML exporters
or the import of prover proofs into Lean.

The whole imports are Basic_classes, Bool, Either, Function, List, Maybe,
Num and Tuple. The driver checks their names against each backend's
printed environment and uses the [mathematical profile](lem-cross-target.md)
for the untouched files. The optional JSON report separates these
comparisons, the executable source values and the printed assertions,
including which propositions each native kernel negated.

#### Equations in the consumer's model

The [closed rows](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Branches/Defs.lean)
bind two comparator functions and two payloads on each side, even if the
right side discards them. [`substitution_iff`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Branches/Thms.lean)
works at **any** ground substitution of the saved four-parameter symbol.
Given agreement at the published injections and LT/GT, the equations
hold exactly when the operation agrees with the saved method. The
injections exhaust both sum types. Thus the equations determine the
whole function, including its behavior on payload methods the client
never calls. The [target theorems](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Branches/Targets.lean)
use the denotations of visible HOL4 constants or Isabelle/HOL slots in
the model satisfying the equations.

With the native flags, each prover checks and exports 12 closed
equations. Write `F` for `bool → bool`. The four rows occur once for
each of the following type pairs.

| First sum | Second sum |
| --- | --- |
| `F + bool` | `F + bool` |
| `option F + bool` | `option F + bool` |
| `F + bool` | `bool + F` |

The [batch proof](../../../tests/lem/library/structural/OrderingBatch.lean)
checks the ordered sides and all 14 consumer terms against one
[table](../../../tests/lem/library/structural/OrderingModel.lean).
A foreign theory fails to decode. Changing LT to GT is well typed
but fails the equation comparison. `source_values` equates the list of
consumer denotations with the list of linked source values. `signs`
also identifies the three false positions in each altered batch.

The initial table contains the injections, LT/GT, Boolean operations,
identity, the option operations, `boolCompare` and the client helpers.
It excludes all three Either comparator instances. With those initial
values fixed, `determined` characterizes agreement on the entire table
by satisfaction of the 12 installed equations. `consumers_iff` then
gives satisfaction exactly at the true positions. Claim truth is never
an initial condition.

- [HOL4](../../../tests/lem/library/structural/OrderingHOL4.lean) uses
  [one visible principal declaration](../../../tests/lem/library/structural/OrderingDeclarations.lean)
  for the comparator. The check resolves each substitution in a
  separated library with the three qualified type operators. The logical
  translations supply negation and Boolean equality. Closed initial
  values of the other named instances suffice under binders.
- [Isabelle/HOL](../../../tests/lem/library/structural/OrderingIsabelle.lean)
  uses one carrier identification and table for the entire batch.
  Two entries share a slot exactly when both qualified name and ground
  type agree.

Each `joint` theorem provides one standard model for the 12 equations
and all 14 propositions of that client and prover, with no remaining
alignment hypotheses. The four witnesses are separate. They impose no
equations at unobserved specializations and do not model all axioms of
the stock prover theories. In particular, the source's OCaml/Coq-only
class instance is outside the native comparison.

Add `--out certificates` to the replay command to retain the checked
input, proofs and compiled modules in a new directory. Put **one** of
`Clienthol`, `Alteredhol`, `Clientisa` or `Alteredisa` on `LEAN_PATH`
and import `OrderingHOL4` or `OrderingIsabelle` to reuse
`Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native.joint`.
The JSON report includes both sides of every exported equation.

#### Polymorphic kernel equations

To inspect the **stored** equations before ground specialization, run

```sh
python3 -B tests/lem/ordering.py --hol4 /path/to/HOL --isabelle \
  --polymorphic --report ordering.json --out certificates
```

Either native flag also works alone. This option uses the same isolated
theories and declaration slices as the ordering replay. It adds a
`polymorphic` field to each selected native report. Import
`OrderingPolymorphic` from one client directory to use the
[checked statements](../../../tests/lem/library/structural/OrderingPolymorphic.lean)
in `Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Schemas`.

- [HOL4](../../../tests/lem/library/structural/OrderingSchemas.sml) exports
  the entire conclusion of `either_setElemCompare_def`. Its four universal
  binders enclose an equality with a pair case and nested sum cases. The
  two method variables occur at depths 7 and 6 in the innermost branches.
  Four separately proved constructor consequences follow the definition.
- [Isabelle/HOL](../../../tests/lem/library/structural/OrderingSchemas.thy)
  takes both sides of each installed `either_setElemCompare.simps` theorem,
  abstracts its two method variables and two payloads, and proves the
  universal closure. The wildcard payloads stay bound. Only type variables
  of sort `HOL.type` are admitted.

In both streams type parameters are numbered by first occurrence in each
proposition. For the [printed scheme][either-order] the order is
`'d, 'b, 'c, 'a`. Calling their carriers `A, B, C, D`, the methods have
inputs `A, B` and `C, D`. The two sums are `A + C` and `B + D`.
Uniform renaming preserves the statement. Exchanging arguments at a
particular occurrence or identifying two parameters changes it.

The [quantified reader](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Quantified/Read.lean)
takes ordered global occurrences and binder types. It reconstructs
applications and variable indices from the fields, compares the entire
encoding, then runs the Core type checker. It uses the supplied nominal
types and the supported native type tags. It does not infer arbitrary
nominal families from strings.
[`read_exact`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Quantified/Thms.lean)
proves exact field, reference and binder recovery. `read_reduct` transports
the resulting slot model along a signature inclusion with equal type
layouts, a matching slot prefix and agreement at these occurrences.
`Law.transfer` compares the quantified term with equality under all
assignments to its bound variables. It requires agreement only where
operations occur, including equality and universal quantification.

In the [Either fragment](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Polymorphic/Defs.lean)
a qualified name and instantiated type determine the reference and all
type arguments. [`assignment_iff` and `principal_iff`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Polymorphic/Thms.lean)
align only the observed non-comparator operations. HOL4 needs the pair
and case operations and the two order tokens. Isabelle needs the sum
injections and tokens. Both need the logical operations. The proof
derives equality with the linked principal method for every assignment
of four pointed carriers, without any law on the payload methods.

One Core interpretation of each checked link satisfies both presentations
simultaneously. The HOL4 and Isabelle/HOL satisfaction theorems use the
indexed target translations, which can change the room or interpretation
with the assignment. They do not construct one deep native kernel model
for all polymorphic occurrences. `overlap` checks the qualified name,
type and value at the three instances in the ground models above.
The 56 signed observations still refer to those four ground batches.
Native extraction and printer correctness remain outside Lean.

Both provers emit six [controls](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Sums/Polymorphic/Tests.lean)
after the positive equations. Three true equations swap the methods,
collapse four types to two, or reverse the payload binders. None decodes
as the original Left/Left equation. Two more true equations have identical
binder types and globals but choose different bound variables of the
same type on **both** sides. The reader recovers the changed term.
Moving only the right-hand occurrence falsifies the equation at Boolean
payloads. Each kernel proves its negation and Lean refutes the decoded
body in the linked interpretation. Foreign names, out-of-scope indices,
ill-typed uses and trailing fields are separate Lean-side mutations.

The [common-prefix replay](lem-shallow.md#optional-mathematical-tuple-and-function-benchmark)
can reuse completed file links on a checked carrier plan. The eight
intact mathematical imports still receive a separate executable comparison.
The ordering value proofs use slices. The full Num and List layouts and
the link of the intact client remain kernel proof obligations.

[bool-order]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L280-L285
[maybe-order]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L60-L65
[either-order]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L59-L65

### Partition

The [partition proof](../../../Silmaril/Logic/Lem/Recursion/Spine/Partition/Thms.lean)
checks the recursive declaration and both selected printer sites in a
Standard link of the original block. `Recursion.Spine.Partition.linked_sum`
uses the named constructors at arbitrary payload types. `agrees_iff`
characterizes agreement by the three [sum_partition clauses][sum-part].
`after` transports the result through checked extensions. See the
[recursion guide](lem-recursion.md) for the closed target interpretations.

## Lean kernel replay of the complete Maybe file

```sh
python3 tests/lem/structural.py --kernel-maybe
```

The optional replay reads the **entire** [Maybe file][whole-maybe],
including the ordering and set instances and the printer declarations.
It selects original dependency declarations from Bool, Basic_classes
and Function. These include the Boolean operations, the Eq class,
default and target inlines, the Boolean and ordering instances, the
ordering type, the Ord and SetType classes and identity. The
[driver](../../../tests/lem/structural.py) lists the ranges. It builds
a temporary parse certificate shared by the two selections.

The [kernel test](../../../tests/lem/library/structural/MaybeAssertions.lean)
proves `original`. For either HOL or Isabelle there is a successful
`Standard.linkSources` with full predicates. Its 23 closed observations
have exactly the qualified names read from the pin, in order, and
all return true. Each of the four named polymorphic propositions is
present and true. The proof checks the entire Maybe schema in a
table that also contains the ordering type. It uses the actual
Boolean method and the logical option comparator. Option cases
separate Nothing from Just and distinguish Just false from Just true.
The result includes the annotated fourth bind with its unused argument.

The four propositions use the
[shared Maybe equations](../../../Silmaril/Logic/Lem/Shallow/MaybeClaims.lean)
at the newly allocated carriers. No external agreement or instance
coherence hypothesis is required. The test audits the transitive
axioms of the combined theorem. It does not prove the claims of the
complete dependency files, emission correctness or a denotational
law for the ordering instances.

[whole-maybe]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem

## Checks in the two native kernels

The optional [native replay](../../../tests/lem/structural_native.py)
fetches the same pin and asks Lem for all auxiliary propositions.
Use either or both flags. Put Isabelle2026 on the path and supply a
built checkout of [HOL4][holthe].

```sh
python3 tests/lem/structural_native.py --isabelle --hol4 /path/to/HOL
```

The script copies verbatim propositions into temporary checking
theories and supplies proofs. The source files, generated definitions
and propositions remain unchanged. The counts exclude locally stated
comparison laws.

| Prover | Source assertions proved | Emitted propositions proved, including assertions |
| --- | --- | --- |
| Isabelle2026 | 64 of 64 | 88 of 90 |
| HOL4 | 64 of 64 | 86 of 89 |

The table counts the six roots only. Both kernels also prove all 31
imported assertions from Bool and Basic_classes. Together with the 23
from Maybe, these are the 54 emitted assertions of Maybe's import
closure. Function contributes none. The compiler's automatic auxiliary
level suffices for the two imports. The [independent Bool
replay](../../../tests/lem/cross_target.py) can also prove the original
22 observations in Lean with `--kernel-bool`.

Both kernels prove the emitted option map and bind equations.
For [partitionEither][part], Isabelle proves the emitted equation
against the original [sum_partition][sum-part]. HOL4 uses the emitted
recursive definition `SUM_PARTITION`. In each theory induction gives
the pair of lists obtained by filtering on each tag and then taking
its payload. This preserves order and duplicates. Separate theorems
exercise all comparison branches and Function's curry and uncurry.

The limitations of the emitted propositions are reproducible.

* Both targets emit a total `fromJust_def_lemma`. Instead of asserting
  it, each kernel proves that it holds exactly when the selector on
  None agrees with `failwith` at the original message.
* Isabelle rejects `isJust_def_lemma` because of the unparenthesized
  negation after equality. The separate `just_agrees` proves the
  Boolean identity. Isabelle proves `THE_spec` as emitted.
* HOL4 rejects the empty binder in `eitherEqual_def_lemma`. The
  separate `sum_eq` proves equality for the two equality methods.
  The test also resolves `$THE` to `option$THE`, checks its scheme,
  and observes the rejection of the predicate application in
  `THE_spec`.

Isabelle checks the six declaration bodies in individual theories
above the pinned `LemExtraDefs.thy` and the emitted ordering type,
tag tests, case function and class record. Proof skipping is disabled. Every inspected theorem
has no hidden hypotheses, extra sort hypotheses, pending unification
pairs, premises or transitive oracles. HOL4 builds the emitted Bool,
Basic_classes, Function, Tuple and Maybe scripts. It checks the three
Either definitions and the pinned failure definition in a separate
[theory](../../../tests/lem/library/structural/native.sml).
Each checked theorem has no hypotheses and an empty or disk tag.

These checks do not build the full upstream theory imports, run the
generated proof suggestions, or identify the kernels with Lean.
The Lean partition theorem checks the translated body. Connecting a
separately printed operation to that theorem requires its three equations.

[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[tags]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L102-L123
[meq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L35-L52
[eeq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L39-L57
[part]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L128-L158
[sum-part]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L729-L739
[the]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function_extra.lem#L36-L41
[theopt]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L1115-L1143
[holthe]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/optionScript.sml#L176-L180
[selector]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe_extra.lem#L14-L20
[map-bind]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L159-L194
[from]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L137-L144
[holsome]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/coretypes/optionScript.sml#L794-L802
[holcond]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/bool/boolScript.sml#L148-L151
