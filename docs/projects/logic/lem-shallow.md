# Using linked Lem functions and assertions in Lean

[Shallow][defs] gives native Lean names to values and proof goals in a
[Lem development][linker]. The [worked example][examples] imports the
three-parameter [composition declarations][comb] verbatim, with a separate
client file. It proves one assertion in two ways and refutes another.
The imported excerpt is two complete declarations from `function.lem`.
The example does not load the rest of the upstream library.

## A first client

```lean
module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow

def files := lem_files% [
  "client.lem" => "import Flip assert twice : Flip.neg (Flip.neg true)",
  "flip.lem" => "let neg x = if x then false else true"]

def linked := lem_standard% files .hol
def ref := lem_export% linked.development ["Flip", "neg"] ⟨0, .arr .bool .bool⟩
def neg : Bool → Bool := lem_at% ref []
def twice := lem_claim% linked.development ["Client", "twice"]

theorem neg_eq (x : Bool) : neg x = (if x then false else true) := by lem_rfl
theorem body : twice.claim.run = neg (neg true) := by lem_rfl

theorem proved : twice.Holds := by
  rw [Shallow.NamedClaim.Holds, body, neg_eq, neg_eq]
  rfl
```

Keep `import all` in the file that certifies literals. It makes the
parser and adapter implementations available for kernel reduction. Consumers of the
resulting declarations can use ordinary imports. Expose definitions if
subsequent modules need to reduce them. Prove equations once and use
`rw` or `simp` on those equations in larger proofs.

## Read an imported definition and prove the whole link

[ReadingExamples](../../../Silmaril/Logic/Lem/Shallow/ReadingExamples.lean)
is a runnable two-file tutorial. Build it with
`lake build --wfail +Silmaril.Logic.Lem.Shallow.ReadingExamples`.
Use `import all Silmaril.Logic.Lem.Shallow.Reading` in the file that
checks the literals and `open scoped Silmaril.Logic.Lem.Shallow`.
The client imports a polymorphic conditional and proves a theorem about
an arbitrary predicate on its arguments.

```lean
def sig : Elaboration.Signature := ⟨["a"], .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩
def imported := lem_read% linked.development ["Choice", "pick"] sig
def pickNat : Bool → Nat → Nat → Nat := lem_at% imported.value [⟨Nat, 0⟩]
example : pickNat false 3 5 = 5 := by lem_rfl

def goal := lem_goal% linked.development ["Client", "prefer"]
theorem proved : goal.Holds := by lem_apply_curried prefer
theorem transferred : Shallow.TargetsHold linked.development := by lem_targets [proved]
```

Here `linked` comes from `lem_standard%` and `prefer` is a handwritten
Lean theorem using the imported function equations. The tutorial certifies
the exact `Standard.linkSources` result. `Reconstruction.sources_eraseBuild`
recovers every input file in dependency order, including the text and spans.
In this example the scheduler reverses the two files.

The [reading](../../../Silmaril/Logic/Lem/Shallow/Reading.lean) retains
the canonical public value, the located `.rhs`, the defining namespace
and job, and the intrinsic `.result.tree`. Its `.result.emits` certifies
equality with the saved Core term. Rewrite with `imported.meaning_eq δ`
to use native function equations on the source tree at any type assignment.
This requires an enabled policy, as supplied by Standard. The ordinary
[reader](lem-expression-reader.md) checks parameter names on signed jobs.
The default depth is 64. Supply `depth n` to change it. An exhausted
search, unsupported form, absent saved body or wrong signature can prevent
reading even when the link succeeds. Inspect `Read.ordinaryDefinition?`
for an optional result. Custom forms use `Read.definition?` with their
own handlers and realization laws.

For cases and vector positions, `lem_import% linked ["Flag", "flip"] flipSig`
uses `Read.Mixed.public?` with the profiles from `Read.Mixed.standard linked`.
The tutorial shows the ordinary reader declining a Boolean match and the
mixed reader certifying its first matching arm on the Isabelle selection.
`Read.Mixed.denotes` identifies the native function with this source
meaning. `Read.Mixed.hol4` and `Read.Mixed.isabelle` identify the induced
target values. Use `Read.Mixed.public?` directly to vary the depth or inputs.

`lem_targets [h₁, h₂]` checks the full ordered list of obligations against
the claims proved by the supplied `.Holds` theorems. A name collision
cannot hide a different body. For larger proofs use `Shallow.targets_iff`
with coverage by membership. The [whole-link laws](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Instances.lean)
give all equations and goals in internal standard HOL, every supplied HOL4
vocabulary and the induced Isabelle/HOL model. All three interpret **one**
selected link in its designated runtime. This does not run external provers
or change source target selection. The tutorial refutes a well-typed
assertion in a continuation and proves that the extended transfer is false.

For a different model, `imported.admitted` identifies the exported symbol
with the interpretation of the same tree in that model. It requires
membership in the linked contract, a key absent from the starting world,
and standard data and list operations. The model may interpret other
imports differently. [Admission by source clauses](../../../Silmaril/Logic/Lem/Standard/Denotation/Source/Thms.lean)
requires permitted primitive inputs, realization laws for the chosen clauses,
their source equations and every uncovered history equation. For goal
transfer to another realization of the runtime,
`EquationCompiler.runtime_goals_at` requires all compiled equations and
agreement on the entire primitive input table, including carriers.

## Match the whole source and reuse a Lean proof

The [packet tutorial](../../../Silmaril/Logic/Lem/Shallow/WholeExamples.lean)
checks two complete named files. One declares a polymorphic datatype and
a function that matches a pair. The other imports it, introduces a module
alias and states a theorem. Run
`lake build --wfail +Silmaril.Logic.Lem.Shallow.WholeExamples`.
Use `import all Silmaril.Logic.Lem.Shallow.Whole` and `open scoped Shallow`
inside the Lem namespace. These are the main steps after `lem_files%`.

```lean
def linked := lem_standard% files .hol
theorem exactLink : Standard.linkSources .hol _ = .ok linked := files.standard_ok _
attribute [local irreducible] linked
noncomputable def checked := lem_whole% linked
def route := lem_public% linked ["Client", "W", "route"]
def q := lem_goal% linked.development ["Client", "delivered"]
def matrix := lem_matrix% linked q
```

`lem_native% route.value δ` instantiates the function at a type assignment
and the expected Lean type. Both type conversions require kernel equality.
Keeping the link locally irreducible avoids expensive elaborator unfolding.
The tutorial proves the function equation once, then rewrites it in the
handwritten theorem `delivery`. The same proof works on both selections.

```lean
theorem proved : q.Holds := by lem_apply_curried delivery
theorem source : checked.SourceHolds q := (checked.source_iff q).mpr proved
theorem targets : Shallow.TargetsHold linked.development := by lem_targets [proved]
```

The [client](../../../Silmaril/Logic/Lem/Shallow/Whole.lean) offers three
ways to inspect this proof.

* `checked.tree` and `checked.agrees` give a whole typed batch matching the
  issued jobs. `checked.ready` supplies the positional premises for
  installation proofs. `checked.goal q` selects its first matching claim.
  `checked.lookup` proves agreement with the link's lookup, including
  absence. `checked.targets_iff` quantifies over **all** goal trees, even
  when keys repeat. It uses the three designated interpretations above.
* `matrix` is a computable [Combined reading](lem-expression-reader.md)
  of the original claim in its preceding world. `checked.matrix_iff q matrix`
  equates its universally quantified truth with that of the selected batch
  tree. The two derivations need not be identical.
* `route` retains the public spelling, canonical key and located job.
  `checked.public_site route` places it in the batch schedule.
  `Read.Combined.denotes`, `.hol4` and `.isabelle` relate the exact
  saved function to source evaluation at every type assignment.

`lem_public% linked path` delegates signature recovery to
`Read.Combined.job?`. Supply `lem_public% linked path sig` to check an
explicit signature. For a class-installed value, `lem_qualified% linked path`
recovers the written or inferred header and ordered requirements. Use
`lem_public% linked path sig with needs` to specify them instead.
These last two forms use the [lexical class reader](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Linked/Read.lean).
Its `.denotes` also quantifies over dictionary arguments.

The tutorial's `Gate` file declares a class, defines `valid` before a
Boolean instance is registered and states a polymorphic lemma using
that instance. A single equation about `valid` for every predicate
supplies the Lean proof. The default bundle checks all four jobs
and `lem_targets` transfers the result. The example uses an inferred
header. The default also checks pending class signatures for a written
qualified `val`. A public value reading by itself does not certify that
additional installation.

The default uses [`Reconstruction.Whole.readLinked?`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Standard.lean)
with the shared Standard bundle. To reuse the executable certificate,
split `lem_whole% linked` into two steps.

```lean
def certificate := lem_certificate% linked
noncomputable def checked := Shallow.Matched.ofCertificate linked certificate
```

Each ordinary definition and claim in `certificate.readings` keeps the
lexical reader's actual `.result` and the equality `.read`. The batch
projects these trees directly. Only declaration blocks and installation
witnesses use classical choice from proved existence. `checked.goal q`
needs no separate matrix check. Use `lem_matrix%` when you also need the
computable Combined expression result for that particular obligation.

To add contracts, compose `(Whole.Bundle.standard linked.prepared 64).union extra`
and supply the resulting `.install` with `lem_whole% linked with installs`.
This argument replaces the default installation callback. Both
`lem_certificate%` and `lem_whole%` accept `using reader` for a complete
`Whole.ReaderAt` at the same policy and carriers.
`goal_iff` takes a realization proof for a custom expression alignment.
The guarded profile supplies this proof for the designated runtime.
For other admitted models, [`Standard.Denotation.Whole.aligned`](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean)
takes `checked.ready` and a proof that the alignment implies the chosen
input law for every accepted installation. Alternatively, `matched`
requires that law on the chosen trees via `withInputLaw`. A bundle union
justifies the branch selected for each job. It does not give both input
laws on overlapping contracts. Expression meanings in other models
still need their local realization laws. A successful read establishes
no claim's truth.

The convenience readers use depth 64. `Whole.reportLinked linked 64`
identifies declined jobs by position, and `Whole.reportLinked_all` relates
the report to certificate availability. Executable acceptance can still
leave a kernel check stuck. A polymorphic vector projection in the packet
function succeeded in executable reading but did not reduce in the
Standard kernel check. The tutorial tests the pair pattern, a missing
contract, an invented spelling and a forged constant at the claim site.

## Extend a checked import under a larger policy

[PolicyExamples](../../../Silmaril/Logic/Lem/Shallow/PolicyExamples.lean)
links the unchanged [negation section of Bool](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem#L15-L29)
as `bool.lem`, including the target directives and two assertions. The
locations are relative to this excerpt. A client defines a polymorphic
choice function and proves a claim by rewriting its equation. A second
client has a readable but false claim. Run
`lake build --wfail +Silmaril.Logic.Lem.Shallow.PolicyExamples`.

For `lib` and `more` produced by `lem_files%`, prepare the carriers for
`(lib.append more).val`. The example uses the Isabelle selection and
the library's Unfoldr supplement. The policy is active during linking
and reading. These files do not define an unfoldr. Given this `setup`,
the essential steps in a `noncomputable section` are

```lean
def imports := lem_link% lib with setup.rules setup.prepared.types setup.hooks
theorem first : linkSourcesWith _ _ setup.hooks _ = .ok imports := lib.link_ok _
def reader := (Whole.Bundle.component setup.prepared setup.incl 64 setup.hooks).readerWith
  setup.prepared setup.incl 64 setup.hooks
def checked := lem_whole% imports using reader

def tail := lem_suffix% imports more setup.hooks
def allFiles := more.appendBuild imports tail
theorem exactLink : linkSourcesWith _ _ setup.hooks _ = .ok allFiles :=
  more.appendBuild_ok imports tail first
def next := lem_certificate% tail.val after imports using reader
def both := checked.append (MatchedBuild.ofCertificate next)
```

Use the same syntax with the full reader for a library setup or a
[specialized bundle](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Supplement/Thms.lean).
A component includes the original operations. It does not establish
priority over overrides. Installation checks must accept the actual
publications. Where required, supply separate proofs about allocations
and primitive specifications. For an existing `Whole.Certificate R b`
of a bare build, use `MatchedBuild.ofCertificate` directly. The
`lem_public%`, `lem_qualified%` and `lem_matrix%` shortcuts still
take Standard links. On an extended build use `lem_read%` for ordinary
definitions, `lem_export%` for a symbol at an explicit scheme, and
`both.goal q` for the original matched claim. In the tutorial the
ordinary reader alone could not certify `choose`. Its symbol projects
with `lem_export%`, and the containing reader checks the whole suffix.

`tail.property` proves the actual `linkAfter` equation. `appendBuild_ok`
requires the prefix's source equation with the same rules, carriers and
hooks. `checked.append` uses both matched trees at the same alignment
and the exact intermediate registry and world. Only the suffix reader
runs. Linking new declarations may still inspect imported data. For a
Standard prefix `d`, pass `d.prepared.hooks` to `lem_suffix%` and use
`more.cachedAfter d ⟨_, tail.property⟩` to retain a Standard link.

* Given `pre : TargetsHold imports.development` and
  `post : TargetsHold tail.val`, use
  `(TargetsHold.append_iff _ _).mpr ⟨pre, post⟩` on the combined build.
  The reverse implication detects a false claim in either batch.
* For one named import `q`, `q.append_eq tail.val` certifies the same
  proposition at the first matching name. Feed the equation to
  `NamedObligation.ofEquation` and `.holds_eq` to reuse the original
  proof even if other obligations remain open.

The laws use the saved lexical bodies, including their chosen dictionaries.
The [Gate continuation](../../../Silmaril/Logic/Lem/Shallow/WholeExamples.lean)
checks a second instance that changes the answer to `valid true`. The
old theorem still holds in the joined tree without reselecting its
instance. First-hit lookup gives
no proof of later occurrences. The guarded `.source_iff` and
`.targets_iff` require an enabled initial policy, automatic for a
`DevelopmentWith`. A suffix starting in an abstract world can supply
this fact using the prefix extension's `.rules_eq`.

## Standard imports

[Shallow.Standard][standard-client] uses the [standard linker][standard].
Application code needs no hook installation. The [list example][standard-examples]
proves that a polymorphic pattern match implements Lean's `List.headD`
on every list. Its client imports the function and contains both a true
and a false assertion.

| Scoped notation | Result |
| --- | --- |
| `lem_standard% files target` | A `Standard.Linked` from `Standard.linkFiles` on the certified syntax trees. |
| `lem_standard% files target with Standard.fullPredicates` | Logical link with classical quantification and structural comparison. Use in a `noncomputable` section. |
| `lem_resume% imports more` | A `Standard.Linked` on the original carriers, indexed by both batches of filename/text pairs. |
| `lem_prepare% target (files.val ++ more.val)` | The entire batch's prepared table and policy in `.val`, with the exact successful preparation equation in `.property`. |
| `lem_start% files prepared.val` | A prefix checked with the already prepared policy, carriers and hooks. |

Use `lem_standard%` once for a complete development. To resume when
later files introduce new carriers, prepare **all** the parsed inputs
first, start the prefix with that table, then resume with the remaining
batch. Preparation alone does not import a module. Source dependencies
must still be available at each link. The example checks that a later
`Flags.flag` declaration and its `selected` binding link only after
preparing both files. It proves the later Boolean assertion separately.
The `Maybe` example takes the upstream [datatype][maybe-type] and
[eliminator][maybe-elim] declarations verbatim. Its preparation certificate
checks that `Maybe.maybe` is allocated with one type parameter and no
size parameters. `Maybe.linked_ok` certifies the HOL link, including
the eliminator. A second check certifies successful Isabelle selection.
For the HOL runtime, `maybe_nothing` and `maybe_just` prove the
default and payload equations at every pair of pointed carriers.
The inputs are built by the realized nominal constructors. The proof
compares finite field layouts with the [structural library](lem-structural.md)
and uses the allocator's own prior type heads.

`Parsed.standard_ok` proves equality with `Standard.linkSources` given
successful `Standard.linkFiles` on the exact parse. `Parsed.standardWith_ok`
gives the equation for the explicit predicate model. Use
`prepared.val.withPredicates (some Standard.fullPredicates)` to start
a logical prefix with carriers prepared for a larger batch. `Parsed.resume_ok`
proves equality with `Standard.linkAfter` given success of the underlying
continuation. `Parsed.start_ok` identifies the prefix with
`Standard.Prepared.start` under the supplied plan. Preparing only the
prefix could choose different carriers. Each linked result exposes
`.source.parsed`, `.prepared` and `.development`.

The value and claim theorems below apply under the **combined** rules
and designated runtime. Membership of a component in the policy does
not establish that the component governs every accepted occurrence.
To invoke a component theorem, discharge its own hypotheses for that
node. [Standard.Thms][standard-thms] provides `Prepared.ownsRelations`,
`governsRecursion`, `governsClass` and `governsInstance` for the
corresponding declarations. Source occurrence and target selection
remain hypotheses wherever the component theorem requires them.
`Prepared.patternOrigin` needs a lowering in a world with the prepared
rules and an expression satisfying `Pattern.Linker.needsStep`.
`Prepared.governsSugar` covers the collection forms specified by
`Sugar.Adapter.Governed`. Ordinary list literals have multiple lowerings.

## Selection and explicit policies

The smaller client uses `Shallow.Thms` and `Shallow.Notation` with
`import all Silmaril.Logic.Lem.Shallow.Notation` for literal replay.
It can select values and claims from any of the three source linkers.

| [Scoped notation][notation] | Result |
| --- | --- |
| `lem_files% ["name.lem" => "text", …]` | A `Parsed` value indexed by the exact filename/text pairs, with proof of `parseSources`. |
| `lem_basic% files target` | A closed `SourceDevelopment` for the original `linkSources`. |
| `lem_link% files` | A `SourceDevelopmentWith` using HOL target selection, the unit type model and empty hooks. |
| `lem_link% files with rules types hooks` | The same API with explicit `Rules`, `Core.TypeModel` and matching `Hooks`. An `Adapter` supplies `.hooks`. |
| `lem_after% imports files hooks` | Continue from checked source imports under the same rules and carriers. The source index concatenates both batches. |
| `lem_export% b path scheme` | A `Value` with public resolution, canonical key and world lookup at exactly this scheme. |
| `lem_at% v [A, B, …]` | Apply the designated runtime to the symbol at these `HOL.Pointed` carriers, in parameter order. |
| `lem_claim% b key` | A concrete `NamedClaim` with proof of lookup. Its `.Holds` is a separate proposition. |
| `lem_goal% b key` | A `NamedObligation` from the complete list. Its `.Holds` universally closes the Core sentence. |

Here `b` is the `.development` of the selected source linker. The public
resolver handles module and value aliases. Each path component is a string,
so `["Client", "F.comb"]` and `["Client", "F", "comb"]` are distinct.
Claims use canonical labels and preserve the kind, source spans, scope
and checked body. Inspect `.claim.kind` to distinguish an assertion,
lemma or theorem. Target selection can remove a label.

A scheme gives the number of parameters and a `Core.Ty` with zero-based
parameter indices. For identity, use `⟨1, .arr (.param 0) (.param 0)⟩`.
Then `lem_at% v [⟨Nat, 0⟩]` has type `Nat → Nat`. The type argument
supplies a carrier and a point. Lean checks arity and the function type.
For already constructed Core terms, [`lem_value%` and `lem_app%`][core]
remain available.

## Claims quantified over vector lengths

Use [Sized.Check](../../../Silmaril/Logic/Lem/Shallow/Sized/Check.lean)
for a final file of size-polymorphic lemmas or theorems over a Standard
link. Each source claim denotes a family of Core sentences. Each member
has its own context and matrix on the same imported signature. The
ordinary `lem_standard%` and `lem_goal%` keep their fixed-context API.

The [kernel tests](../../../Silmaril/Logic/Lem/Shallow/Sized/Tests.lean)
prove the following claim under both HOL4 and Isabelle/HOL selection.
Import `all Silmaril.Logic.Lem.Shallow.Sized.Check` and
`Silmaril.Logic.Lem.Shallow.Sized.Thms`. Inside
`Silmaril.Logic.Lem.Shallow`, in a `noncomputable section`, write

```lean
def input := lem_files% ["sizes.lem" =>
  "lemma p : forall f v. if (f : vector bool ''n -> bool) v then f v else true"]
def lib := lem_standard% (lem_files% []) .hol with Standard.fullPredicates
def file := lem_sizes% lib input
def q := lem_size_goal% file ["Sizes", "p"]

theorem repeated (n : Nat) (_ : Core.TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (if f v then f v else true) = true := by cases f v <;> rfl

theorem proved : q.SourceHolds lib ∧ q.Targets lib := by
  have hp := q.viaCurried lib repeated (by lem_rfl)
  exact ⟨(q.source_iff lib).mpr hp, (q.targets_iff lib).mpr hp⟩
```

The Lean theorem takes one natural per distinct written length in
first-occurrence order, then a pointed type assignment, then one
argument per leading universal binder in source order. Zero is included.
The tests also prove a two-length, one-type claim by using the equation
of a named import, and refute a different well-typed claim.

[File](../../../Silmaril/Logic/Lem/Shallow/Sized/Defs.lean) retains the
exact parse, Standard planner equation and ordered jobs. The
[correspondence theorems](../../../Silmaril/Logic/Lem/Shallow/Sized/Thms.lean)
relate selected occurrences and checked claims in both directions.
`Claim.reads` supplies an intrinsic tree of the original matrix at each
size. `SourceHolds` uses that selected reading. `targets_iff` concerns
the same imported runtime in internal HOL, every generated HOL4
vocabulary and the induced Isabelle/HOL table. In varying models,
`ground_iff` requires the standard data and vector interpretations.
`models_iff` identifies satisfaction of the entire sentence range.
`entails_iff` reflects consequences when the target covers the admitted
models of the development contract. Checking a claim adds no premise.

Keep definitions and installations in the imports. The terminal file
requires a written size in an ascription. The matrix may be closed
or start with an unrestricted `forall`. Each binder needs domain
information from ascriptions or their function arguments. The numeric
checker rechecks the Boolean matrix
and proves bounds and callee constraints for **all** sizes. There is
no inference of a positive lower bound, class dictionary or unknown
binder type. Name restrictions and other selected jobs are declined.
A numeric import can check even when kernel conversion alone cannot
simplify its implementation. The `keep` regression checks such a call
without claiming a proof of its equation. Run
`lake build --wfail +Silmaril.Logic.Lem.Shallow.Sized.Tests`.

### Quantifiers inside a sized matrix

```lem
lemma p : exists f v. (f : vector bool ''n -> bool) v
```

Use `Standard.fullPredicates` with `including_sizes` or in the imports
of `lem_sizes%`. The [kernel example](../../../Silmaril/Logic/Lem/Shallow/Sized/QuantifierTests.lean)
proves this complete file under both selections. At each natural
length `n` its matrix means
`∃ (f : (Fin n → Bool) → Bool) (v : Fin n → Bool), f v = true`.
The constant true predicate and constant false vector suffice.
Requiring every predicate to accept some vector gives a false claim.
Requiring one predicate to distinguish two vectors gives a claim true
exactly when `n ≠ 0` in each target.

[Closes.retained](../../../Silmaril/Logic/Lem/Shallow/Sized/Thms.lean)
proves that a claim with no leading universal keeps its entire matrix
and introduces no outer locals. [LowersIn.quant](../../../Silmaril/Logic/Lem/Numeric/Source/Expression.lean)
takes one unrestricted name at a time. The [source tree](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Scope.lean)
keeps the polarity, binder list and original body, extending the local
environment at the current size. The child uses the same expression
rules recursively. [eval_bind](../../../Silmaril/Logic/Lem/Numeric/Source/Quantifiers/Thms.lean)
proves the universal and its Boolean dual over the whole instantiated
carrier. Checking uses a typed symbol and its law without searching for
witnesses or enumerating functions.

The plain sized reader obtains the certified universal symbol from
the primitive inclusion at the claim's lexical position.
[In varying models](logic-hol4.md#lexical-claims-and-definitions-at-arbitrary-lengths),
`payloads_bind` requires agreement on that polymorphic symbol and the
child's primitive inputs. Written globals can vary. Missing logical
support, duplicate names in one binder list, restricted binders and
undetermined domains are declined. Nested binders hide outer names
when proposing domains. The separate conditional class and range
reader does not enable this operator.

For a native comparison, save the lemma above in `chosen.lem` and
use the built [Lem](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
and [HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f)
checkouts.

```sh
"$LEM/bin/lem" -lib "$LEM/library" -hol -isa -auxiliary_level all chosen.lem
"$HOL/bin/Holmake" -I "$LEM/hol-lib" chosenAuxiliaryTheory.uo
```

Lem accepts both selections. HOL4 rejects `(bool,(* 'n *)) vector`
in `parse_type` before reaching the generated `ALL_TAC`. Isabelle's
auxiliary file retains `''n`. It was not replayed. Lem also accepts the
unused outer binder in the shadowing regression, which the sized
reader cannot type from the inner ascription. Both reject the duplicate
binder and inconsistent width. The Lean theorems concern families of
interpreted sentences. They establish no printer or native proof claim.

### Interleaved claims in a complete source batch

Add `including_sizes` to `lem_standard%` to check claims anywhere
in the original files, including an imported file. Use `lem_size_goal%`
for either kind of obligation in this history. For example, with
`import all Silmaril.Logic.Lem.Shallow.Sized.History.Link` and
`import Silmaril.Logic.Lem.Shallow.Sized.History.Thms`, in a
`noncomputable section` inside `Silmaril.Logic.Lem.Shallow`, write

```lean
set_option maxRecDepth 16000
def files := lem_files% ["client.lem" => "open import Lib
lemma early : forall f v. if (f : vector bool ''n -> bool) v then true else flip (f v)
let flip b = if b then true else false
assert local_test : flip true",
  "lib.lem" => "let flip b = if b then false else true"]
def b := lem_standard% files .hol with Standard.fullPredicates including_sizes
def q := lem_size_goal% b ["Client", "early"]
theorem imported (n : Nat) (_ : Core.TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (if f v then true else if f v then false else true) = true := by cases f v <;> rfl
theorem early : q.Targets b := (q.targets_iff b).mpr (q.viaCurried b imported (by lem_rfl))
```

The [regression](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Tests.lean)
also proves a nested claim in the imported file and the fixed assertion. It
checks the complete ordered list for both selections. On Isabelle/HOL
the same matrix occurs again after the local definition. That later
claim is false at length zero. A reference to a future declaration or
to an unimported file fails checking.

* [History.link](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Link.lean)
  returns a `History.Linked` for the complete parse. It uses the
  common preparation, dependency picker, registry, planner and
  forwarded hooks. The per-file `planned`, `compiled` and `checked`
  equations identify the actual runs. Ordinary code runs once on the
  ordered projection. Each family is checked in the world at its
  original position in that code.
* [History.Chain.placed](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Thms.lean)
  identifies the origin and remaining extension of each goal.
  `schedule` gives the common linker's unique dependency order.
  `goals_eq` preserves the order, multiplicity, namespace and body of
  all selected claims. `original_iff` relates them to occurrences in
  the input files. `Route.fixed` preserves the compiler's obligations.
* [Goal.sentences](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Meaning.lean)
  uses the final Core signature. A fixed job contributes one sentence.
  A family contributes the range over all natural assignments after
  mapping its selected symbols through the remaining extension.
  `family_models_iff` uses the final model's reduct at the original
  site. `Linked.targets_iff` concerns all selected **goals** in the
  designated runtime and its induced target models. For fixed jobs
  `Holds` uses the checked lexical body. `fixed_source_iff` additionally
  accepts a matching Whole tree with its lexical realization laws.

The mixed history is separate from `Standard.Linked`. It does not
assert that a fixed-context source link succeeded or that a single
finite target layout contains infinitely many sizes. The default family
checker has the same domain and syntax limits as the terminal checker.
Files with name restrictions must use ordinary jobs throughout so
the existing name inspector can check the complete code. No failed
family falls back to an ordinary claim. Run
`lake build --wfail +Silmaril.Logic.Lem.Shallow.Sized.History.Tests`.

### Length classes and callee ranges

Use `including_sizes using policy` to select the rules for the whole
batch. [Policy.component](../../../Silmaril/Logic/Lem/Shallow/Sized/History/Link.lean)
takes a Standard inclusion, the actual hooks and an optional numeric
class component. `Policy.lengthClasses` uses `Numeric.Class.standard`.
`Policy.vectorClasses` installs only the class and numeric adapters,
on definitionally aligned vector carriers. The generic `Policy`
requires a numeric inclusion and proof of carrier alignment.
`History.link` also accepts explicit predicates, reals and a Standard
profile. `Linked.executed` identifies the scheduled run of the chosen
policy and reader on the original parse.

Both presets default to every natural assignment. To use the ranges
required by the source, opt in explicitly. With the same imports as
above, inside `Silmaril.Logic.Lem.Shallow.Sized.History`, write

```lean
set_option maxRecDepth 24000
def vectors {t} (p : Standard.Prepared t) := {Policy.vectorClasses p with ranges := true}
def files := lem_files% ["mix.lem" =>
"class (C ''n) val run : vector bool ''n -> bool end
val first : forall ''w. ''w >= 1 => vector bool ''w -> bool
let first xs = xs.[0]
instance (C 2) let run v = v.[1] end
lemma p : forall v. if first (v : vector bool ''n) then v.[0] else run [|false;true|]"]
def b := lem_standard% files .isabelle including_sizes using vectors
attribute [local irreducible] b
def q := lem_size_goal% b ["Mix", "p"]

theorem first (n : Nat) (h : 1 ≤ n) (_ : Core.TyEnv 0) (v : Fin n → Bool) :
    (if v ⟨0,h⟩ then v ⟨0,h⟩ else true) = true := by cases v ⟨0,h⟩ <;> rfl
theorem proved : q.Targets b := (q.targets_iff b).mpr (q.viaCurried b first (by lem_rfl))
```

The first call requires a nonempty vector. The method call needs an
instance only at width two. No dictionary is a theorem hypothesis.
A closed lemma can omit the leading `forall`. Its Lean statement
still quantifies over every admitted length and pointed type.

* [Demand](../../../Silmaril/Logic/Lem/Shallow/Sized/Conditional/Defs.lean)
  records a free reference, its preceding numeric family and a written
  first-argument ascription. The collector descends through applications,
  conditionals, ascriptions, parentheses, blocks and accesses. It stops
  at binders. The argument must determine every callee parameter before
  assuming any range. Only unqualified callees can contribute bounds.
  An unchecked index cannot introduce a bound.
* [Body.admits_iff](../../../Silmaril/Logic/Lem/Shallow/Sized/Conditional/Thms.lean)
  identifies the domain exactly with the existence of a compatible
  admitted instantiation at each recorded call. A witness is required.
  The checker rechecks the entire Boolean matrix on this domain.
  Other calls and indexing must be valid throughout it. The curried
  statement exposes one premise per substituted range.
* `Body.factory` identifies the lexical factory and its checked layout
  for each length predicate. The [mixed input law](lem-numeric.md#mixed-type-and-length-predicates)
  excludes unbound type dictionaries too. This claim checker supplies
  only the length inventory. It requires a provably constant
  instance width throughout the domain. It never restricts the domain
  to widths with available instances. `Goal.conditional_models_iff`
  uses the final model's reduct for every admitted grounding.
  `Linked.targets_iff` still uses the designated runtime.

The [kernel test](../../../Silmaril/Logic/Lem/Shallow/Sized/History/PolicyTests.lean)
adds a qualified definition, a fixed assertion and an unrestricted
family. Both selections check with the full class supplement. The
compact policy proves the entire batch for both selections. Kernel
conversion of the full supplement's method implementation encounters
carrier transports. The proof for the compact policy does not
identify those two runs.

Pinned Lem [adds substituted callee ranges](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L995-L1011)
during type checking and [drops the resulting ranges at the lemma boundary](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2612-L2632).
Its `-ident` and `-isa` accept the mixed fixture. Its HOL printer
reports an unimplemented numeric-variable transformation. All three
accept the closed lemma and reject a sized assertion, a premature
instance use and contradictory ranges. The Isabelle printer also
accepts a varying method call with an unresolved dictionary and emits
the ranged lemma without a bound. The embedding rejects the former
and proves the latter only on the displayed domain. These checks do
not certify external printer output. Run
`lake build --wfail +Silmaril.Logic.Lem.Shallow.Sized.History.PolicyTests`.

## Polymorphic claims

Use `lem_goal%` for a claim with type parameters or when its form is
unknown. The [standard example][standard-examples] proves a nested
theorem and refutes an annotated assertion. The [manual client][manual]
links this unedited theorem from [§6.4][lem-manual].

```lem
theorem append_empty: forall l. l ++ [] = l
```

The client imports the recursive list equations and locally binds `(=)`
to the Basic_classes structural comparison. It explicitly combines the
recursion and comparison adapters with full classical predicate
quantification. This interpretation supplies equality even on carriers
without an executable equality test. The client proves the interpretation
of the exact imported symbols by kernel conversion and the structural
comparison law. It makes no assumption about an arbitrary Eq dictionary.

```lean
def goal := lem_goal% linked.development ["Manual", "append_empty"]

theorem append_empty : goal.Holds := by
  lem_show ∀ (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier),
    cmp ⟨List (δ 0).carrier, []⟩ (append δ (ρ 0) []) (ρ 0) = true
  intro δ ρ
  rw [cmp_iff, append_eq, List.append_nil]
```

`lem_show` submits the proposed restatement to the kernel by reflexivity.
Here `δ 0` is an arbitrary pointed carrier and `ρ 0` is the list
bound to `l`. The example derives `append_eq` from the two ML equations.
It also checks a lemma that is true when the result carrier is `Unit`
and refutes it with the Boolean identity function.

* `Build.obligations_eq` accounts for every selected claim job in order.
  `Build.claimed` and `NamedObligation.origin` relate the complete list
  to active source declarations. `Build.claims_eq` identifies the
  concrete subset used by `lem_claim%`. `Claim.obligation_sentence`
  and `Development.concrete_iff` recover its original sentence and truth.
* In [claim checking][claim-check], a rigid annotation name has one slot
  per claim in order of first occurrence. The whole Boolean expression
  must check at those parameters. For an unannotated theorem or lemma
  with a leading unrestricted `forall`, the solver can infer parameters
  visible in the domains of distinct names. Parentheses and
  `begin … end` may enclose the quantifier. The [certificate][closure]
  retains source order, resolution and domain inference. The matrix
  must lower at those rigid domains under the original policy.
  Registered schemes, including inline definitions, can propose domains.
  A hook refusal during checking still rejects the claim. Inspect
  `goal.claim.body.params` and `.locals` for the two lists.
* A class overload can propose its plain scheme when the declaration
  at the resolved key agrees with the installed dictionary-taking
  scheme. For each constrained argument the class adapter offers
  dictionaries for the type parameters occurring in that argument.
  These private inputs precede any source locals. Ordered instance search
  checks each use. Truth quantifies over **all** such dictionaries.
  The proposal can include unused inputs. A prerequisite from a
  different class can still be missing. No dictionary laws are assumed.
* Under a monomorphic Boolean binary operator, independent closed
  universals can introduce fresh parameters. Occurrences are distinguished
  by source offset. A predicate applied to a constructor can introduce
  parameters visible in the constructor's type. The entire expression
  checks again, including the operator and each quantifier. Full predicate
  quantification is needed for unbounded domains. The
  [Standard claims client](../../../Silmaril/Logic/Lem/Shallow/StandardClaims.lean)
  proves `Tuple.fst_snd` on both selections with the original pair instance, checks the
  three independent payload types of `Maybe.isJustNothing` and refutes
  a claim with a user-defined `(&&)` that returns false.
* The [length client](../../../Silmaril/Logic/Lem/Shallow/LengthClaims.lean)
  links the original [`List.length_spec`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L80)
  with the recursive definition and the natural number instances. Both
  Standard selections certify two parameters and no outer term inputs.
  The first parameter types the empty list in `length [] = 0`. The
  second types `x` and the elements of `xs` under the nested universal.
  This rule handles a closed list observation with a determined result
  compared to a numeral on either side of a homogeneous Boolean-valued
  operator. In a universal operand, each numeral contributes a fresh
  unknown during domain inference. The original policy must still
  check every literal and method at the resulting types.
* `LengthClaims.Shared` proves the ML equations, agreement with Lean's
  `List.length` and both selected claims using one shared scalar model
  and full predicate quantification. These proofs use separate explicit
  links of the same texts. Transport between propositionally equal
  scalar models obstructs direct kernel conversion of the Standard
  exports. The Standard certificates here establish linkage and scope.
* An [assertion with hidden global type arguments](lem-patterns.md#hidden-type-arguments-in-assertions)
  can retain them as independent parameters. Its linked sentence
  quantifies over every assignment. Retrieve it with `lem_goal%`.
* Outside these forms inference requires an annotation-free resolvable
  matrix and rejects ambiguous hidden instances. Monomorphic quantifiers,
  existentials, restricted binders and expressions requiring adapters
  remain subject to the ordinary expression policy. There is no general
  inference across arbitrary nested quantifiers or class constraints.
  The [Tuple example][tuple-claims] proves the original parenthesized
  [`fst_snd`][fst-snd] for every pair of pointed carriers. It links
  the two projection definitions and the [prover-specific inline
  comparator][inline-comparator] using the manual client's predicate
  model and the pattern and inline adapters.
* `Development.obligation_origin` preserves satisfaction in the original
  runtime. `adapted_sentence` identifies universal truth with validity
  under the pinned contract. `closed_sentence` also varies the nominal
  interpretation. `obligation_target_iff` transfers proofs and refutations
  through a corridor with model expansion. The manual client uses the
  existing HOL4 family expansion with a symbol supply and the Isabelle
  expansion. These are semantic results for the translated development.
* [Joint selection][joint] gives both obligations and matching scopes
  when the declaration is selected by both provers. To equate target
  entailments across distinct developments, `Linked.entails_agree`
  needs sentences mapped from a common fragment, equal carrier
  interpretations and agreement on its globals at every assignment.

### Manual displays and the unequal-length counterexample

In the [manual's lemma][unzip-lemma], the unrestricted conclusion fails
on `[true]` and `[]`. The [original zip][zip-def] discards the unmatched
suffix. Unzipping the empty result gives two empty lists.

[Shallow.Manual.Zip][manual-zip] checks the exact client text, including
`open import Pervasives`. Its small kernel replay uses the existing Bool,
Basic_classes and Tuple declarations in `StandardClaims.Tuple.files`,
the List declarations at lines 34, 86–105, 959–967 and 978–986, and a
reduced list of imports and exports. With full predicate quantification,
`linked_ok` proves success of `Standard.linkSources` for the whole batch
under either selection. `reexports` identifies both canonical List names.

- `zip_linked` and `unzip_linked` identify the two functions on every
  pair of pointed element types. `recover_iff` proves the round trip
  returns both input lists exactly when their lengths agree.
- `comparison` inspects the actual named obligation at its four binders.
  The pair comparison uses structural equality independently of the
  two Eq dictionaries. `true_iff` gives the same length condition for
  the checked Boolean expression, for every assignment and environment.
- `refuted` uses ordinary Boolean dictionaries. `refuted_after` preserves
  this counterexample along a checked world extension. `hol4_invalid`
  takes a HOL4 family supply. It and `isabelle_invalid` rule out
  entailment from empty assumptions in the respective induced target
  rooms. These statements concern the internal interpretations.

```sh
lake build --wfail +Silmaril.Logic.Lem.Shallow.Manual.Zip.Thms
```

#### Whole files

The [checkpoint][manual-check] keeps the full unchanged dependencies.
It extracts the decoded text of the pinned HTML `pre` elements and
joins related displays with one newline. The compiler checks and emits
12 of the 26 individual inputs and six of the eight combinations for
each target. All 34 complete syntax trees agree with the reference
parser. Templates 15–17 are separate syntax errors.

The following results use [Silmaril 9394d742ae][manual-sha] with the
mathematical profile and, for display 12 only, the [extra library
interpretations][manual-supplies]. They count only reference-accepted
inputs. A root job belongs to the displayed file. It may be a foreign
obligation, class declaration or claim.

| Inputs | Reference checked | With root jobs, HOL4 / Isabelle | Scope only | Inactive | Blocked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Individual | 12 | 6 / 6 | 2 / 2 | 2 / 2 | 2 / 2 |
| Combined | 6 | 6 / 5 | 0 / 1 | 0 / 0 | 0 / 0 |

- Among the individual displays, 13, 42 and 44–46 have jobs on both
  selections. The [theory imports](lem.md#client-theory-imports) 7 and
  41 have one job on Isabelle and HOL4 respectively. The opposite
  selections and 51 are inactive. 11 and 12 change scope only.
- Display 43 needs an interpretation of the opaque map family in the
  client's own namespace. The [explicit supply](#supplying-an-opaque-type)
  below adds one success to the earlier table. Display 48 is well-formed. In the full-set
  interpretation [no injective constructor exists][set-obstruction].
  These are distinct limits of the measured profile.
- Prefixing 8, 18, 19, 20 + 21, 22 or 46 + 47 with display 11 links on
  both selections. Isabelle skips the HOL-only body in 19. The
  [mutual group](lem-recursion.md) negates **both** recursive calls.
  Its three jobs are the group and two termination directives. The linked
  functions and the original OCaml output returned true for `even` and
  false for `odd` on inputs 0 through 12. In 11 + 8, the complete
  18-file closure retains the lemma. Its two re-exported functions
  reproduce the unequal-length counterexample on both selections.
- Lem rejects individual displays 8, 14, 18–23, 47, 49, 50 and 52–54
  in isolation. It rejects 11 + 23 at `isSymmetric` and 11 + 48 + 49 + 50
  at `setCompareBy`. The full-set model encounters the recursive field
  earlier. Inactive 52 and 54 have no jobs on either selection, as
  do 19, 23 and 11 + 23 on Isabelle. None count as reference successes.

The ordinary executable profile links eight individual reference
positives and no combinations. The mathematical profile alone links
nine individual positives and all six combinations. These observations
do not prove all claims of the 18 original files or establish external
printer agreement.

#### Supplying an opaque type

The [client for display 43][map-client] supplies the two-parameter
operator `Display43.map`. Its interpretation is the pointed carrier
of partial functions `K → Option V`, including functions with infinite
domain. `Map.map` keeps its distinct nominal identity. This choice
does not prove agreement with HOL4 finite maps or Isabelle's printer.

[Elaboration.Opaque][opaque] combines a client printer policy with the
existing datatype pass and `linkSourcesWith`. The caller supplies one
qualified, unsized head, its interpretation, the expected tokens by
target, the initial model and the list of protected heads. The client
must list every head it wants preserved. The linker refuses reserved
owners and colliding names even at different arities. Carrier allocation
does not put the head in scope. An ordinary local opaque declaration
publishes it. For a selected printer, both the local export and the
visible name must resolve to that head. The adapter installs metadata
without adding an executable value.

Given a successful link, `Linked.meaning` and `Linked.retained` prove
the interpretation of the new head and preservation on the supplied
list. `Linked.printer` identifies the subject, declaration and token of
any installed type representation in this policy. The [kernel replay][map-proof]
proves success for the original `manual/display43.lem`, including the
two trailing spaces. It checks the published head, carrier at every
assignment and both jobs. The foreign job is `fmap` at line 4 on HOL4
or `Map.map` at line 3 on Isabelle.

Only `--supplements` opts into this client. Both unsupplied controls
still stop at line 1, column 6. This leaves display 48 as the only
blocked individual reference positive with the additional interpretations.

```sh
lake build --wfail +Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Tests
python3 -B tests/lem/checkpoint.py --supplements --native --out /tmp/checkpoint.json
```

[opaque]: ../../../Silmaril/Logic/Lem/Elaboration/Opaque/Thms.lean
[map-client]: ../../../Silmaril/Logic/Lem/Shallow/Manual/OpaqueMap/Defs.lean
[map-proof]: ../../../Silmaril/Logic/Lem/Shallow/Manual/OpaqueMap/Thms.lean
[unzip-lemma]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L270-L272
[zip-def]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L958-L987
[manual-zip]: ../../../Silmaril/Logic/Lem/Shallow/Manual/Zip/Thms.lean
[manual-check]: ../../../tests/lem/checkpoint.py
[manual-sha]: https://github.com/hiloopai/silmaril-lean/commit/9394d742ae5ec6ff5095bd22e7928ea3292c4aff
[manual-supplies]: https://github.com/hiloopai/silmaril-lean/pull/11091
[set-obstruction]: ../../../Silmaril/Logic/Lem/Datatype/Source/FullSet/Thms.lean

### Proving several named goals from one batch

Import [Shallow.Batch][batch] to reuse a lookup and its native statement.
Given `h : proposition? b key = some p`, use
`q := NamedObligation.ofEquation h`. Then `q.holds_eq h` gives
`q.Holds = p`. Use `(q.holds_eq h).mpr hp` with a separate proof
`hp : p`. A missing name gives `none`. Typing a false claim can
still produce a named goal.

The [Maybe client][maybe-claims] proves the [four original lemmas][maybe-laws]
for both logical selections with `Standard.fullPredicates`.

```lean
module
import Silmaril.Logic.Lem.Shallow.MaybeClaims
open Silmaril.Logic.Lem.Shallow.MaybeClaims

example : (tagGoal .hol (.inl rfl)).Holds := isJustNothing .hol (.inl rfl)
example : (bindGoal .isabelle (.inr rfl)).Holds := maybe_bind .isabelle (.inr rfl)
```

The [literal batch][maybe-source] combines the certified Boolean prefix
with Basic_classes, Function and Maybe via `Parsed.append`.
`Parsed.start_standard_ok` identifies the staged link with
`Standard.linkSources` when preparation on the **same** parsed batch
returns the supplied plan and linking with its rules, types and hooks
succeeds. Preparation and source linking use the same predicate model,
real model and Standard profile. `MaybeClaims.replay` discharges both
checks with full predicates and the other defaults.

| Claim | Independent pointed type parameters | Residual Eq dictionary indices |
| --- | ---: | --- |
| `isJustNothing` | 3 | none |
| `fromMaybe` | 2 | 0, 1 |
| `maybe_map` | 4 | 1, 3 |
| `maybe_bind` | 4 | 1, 3 |

`statements` checks the four native propositions together. The tag
proof uses the imported Boolean equivalence. The other proofs rewrite
the two constructor equations and use structural comparison. All
dictionaries range freely. The selected inlines require no dictionary
laws. Map and bind use one proof, with injection for map and an arbitrary
nominal continuation for bind. The native laws need a model realizing
the Maybe layout. The client obtains it from the allocated schema.

These are source proofs for the excerpts. Each selection retains five
foreign representation sites. Validating those representations or
reusing the proofs in a different batch requires separate evidence.

### Reusing proofs in a larger development

Import [Shallow.Focused][focused] and open `Silmaril.Logic.Lem.Shallow`.
Use [these Lean examples][focused-examples] when working with imported
functions and qualified claims.

* `lem_apply hp` infers a statement from a handwritten theorem. The kernel
  checks conversion from the named obligation's **declaration-time**
  denotation. `Development.obligation_origin` justifies the step back
  through later conservative extensions. The theorem must include every
  type and local binder.
* `lem_apply hp using [f_eq, g_eq]` rewrites the statement of `hp`
  under its binders before checking conversion. In `via_lists` an
  equation proved from the imported append clauses connects Lean list
  append to `List.++`. `lem_rfl using [f_eq, g_eq]` does the same for
  the right side of an equality. The bracketed arguments follow
  `simp only` syntax, including `←` for the reverse direction.
* `lem_apply_curried hp` and `lem_apply_curried hp using [f_eq]` accept
  separate Lean arguments in context-index order. For example, the
  theorem `join_empty` takes a type assignment and an ordinary list.
  Include any dictionary arguments even when the proof ignores them.
* `lem_apply hp via eq` uses `eq : proposition? b key = some p` and
  `hp : p`. This can reuse a proof from another development whose
  carriers, imports or declaration offsets differ. The equation has to
  establish the actual proposition in the new development.
* `Value.apply_saved` turns a saved body at the canonical key into a
  native function equation for every instantiation. Inspect `bodyAt`
  for the original term or `inlineAt` for the currently preferred one.
  Supply the equality of the **scheme and term** with the saved expansion.
  For a genuine continuation under the same plan,
  `Development.standard_value_eq` already transports a value at its
  canonical key and scheme.

For many goals, check `views b keep` once. Each row contains the canonical
key, starting line, type and local binder counts, and the universal
proposition of the checked body in its own frame. The line and counts
are useful diagnostics. They cannot justify a proof transfer on their own.
`views_lookup` preserves first-match lookup if the filter retains **all**
occurrences of the requested key. `views_hold` covers every retained
obligation, even when keys repeat. Given one equation of the form
`r.toOption.map inspect = some rows`, `accepted_of_view` and
`success_view` recover success and the observation of that successful
result without a second kernel evaluation of the link.

Use `curriedViews b keep` to check a table of statements with individual
binders. `allArgs_iff` covers every dependent environment, including the
empty one. `curriedOrigin_eq` and `curriedViews_eq` identify these
statements with the original ones. The same lookup and proof rules apply.

### Saving the typed link between kernel checks

Import [Shallow.Checkpoint][checkpoint] with `import all` to reduce
the implementation of Standard in a proof. Use a closed definition for
the cursor and compile the module once. An [executable example][focused-examples]
also refutes a false claim and rejects a bad job after a valid prefix.

```lean
module
public import Silmaril.Logic.Lem.Shallow.Checkpoint
import all Silmaril.Logic.Lem.Shallow.Checkpoint
open Silmaril.Logic.Lem Shallow
set_option Elab.async false
set_option maxRecDepth 8192
public section
noncomputable section

def inputs := lem_files% ["use.lem" => "open import Lib
assert yes : id true", "lib.lem" => "val id : forall 'a. 'a -> 'a
let id x = x"]
def prep := lem_prepare% .hol inputs.val
def start := Checkpoint.start 16 prep.val inputs.val
lem_checkpoint prefixDone from start
lem_cache checked from prefixDone
def linked := inputs.cached prep.val checked
theorem replay : Standard.linkSources .hol _ = .ok linked :=
  inputs.cached_ok prep.val checked prep.property
```

The size counts scheduled jobs **within** each file. Zero selects
one batch per file. `lem_cache checked from start` saves all batches.
For an explicit cut, `lem_checkpoint` saves one and leaves a cursor
that can be imported in a later module. `cursor.finish (by lem_rfl)`
checks the remaining suffix directly. Use `import all` on the module
containing the cache for downstream conversion. Ordinary imports suffice
to use its public theorems.

To add imports, start a new cursor with
`Checkpoint.continueFrom size linked more.val`. After checking the
suffix, use `more.cachedAfter linked suffix` and
`more.cachedAfter_ok linked suffix`. This certifies
`Standard.linkAfter` on the existing carriers. If later files need new
carriers, prepare the entire batch before starting the prefix.

* [`Checkpoint.compile_append`][checkpoint-thms] composes two calls to
  `compileWith` with unchanged fuel, forwarding the given hooks along
  the first code extension. `run_link` equates the entire staged
  result with `linkFilesWith`, including failures, for any inputs,
  policy, hooks and size. `run_after` proves the corresponding equation
  for arbitrary existing imports.
* Each cursor has an equation `.same` with the original computation.
  Weak head reduction proposes the next typed payload. Lean checks the
  payload as a safe definition and checks the equation with the pending
  request by conversion. The proof for the final value is
  `checked.property`. Rewrite with this equation **before** reducing
  an observation of `linkFilesWith`, or observe `checked.val` directly.
* `Parsed.cached_ok` also needs an exact parse certificate and the
  equation for preparation on the **same ordered files**, target,
  predicate interpretation, real model and profile. It gives equality
  with `Standard.linkSources`. `Parsed.cached_eq_start` connects the
  cached result to an existing `Parsed.start` under the same plan.
  Claim truth still needs a proof.

#### Sharing imports between whole-source links

[FocusedExamples.Shared][focused-examples] links two roots on the same
mathematical profile. An import precedes its prerequisite in the input.
A later file declares a new nominal type. Both roots reuse the typed
prefix. The example proves one assertion, refutes another, and rejects
a duplicate module and a preparation missing the later type.

For closed inputs, add `import all Silmaril.Logic.Lem.Standard.Carriers`
to the imports above. Given separately parsed batches `common` and `a`,
prepare for **all** declarations before compiling the prefix.

```lean
def profile := Standard.mathematical .hol
lem_plan plan for .hol from (common.append a).val with profile
attribute [local irreducible] plan Standard.Prepared.rules
def start := Checkpoint.start 32 plan common.val
lem_cache saved from start
def shared : Checkpoint.Cache plan common.val := saved

def imports := common.cached plan shared
def cursor := Checkpoint.continueFrom 32 imports a.val
def complete := shared.append (cursor.finish (by lem_rfl))
def linked := (common.append a).cached plan complete
theorem replay : Standard.linkSources .hol _ (profile := profile) = .ok linked :=
  (common.append a).cached_ok plan complete plan.checked
```

`lem_allocation%` retains file metadata, source text, type and witness
declarations, and module declarations. It reduces this smaller input
once to propose a plan. `lem_plan` emits `plan.checked`, an equality with
`Standard.prepare` on the **original** batch. If conversion cannot
certify the proposal, use an explicit plan and preparation proof. For
another root, import the shared cache and prove preparation on that
root. Different nominal allocations may require a new cache. No jobs,
scopes or foreign sites are filtered in the link.

* `Checkpoint.append_ok` needs success of `linkFilesWith` on the prefix
  and `Elaboration.linkAfter` on the suffix with the same rules, types
  and hooks. A successful priority pick persists under appending files.
  The proof derives whole-batch validation, forwards the original hooks
  along the checked files and uses final separation on the extended
  registry and world. Neither input list needs to be in dependency order.
* `Cache.scheduled` recovers the actual priority schedule.
  `shared.reindex other` requires a schedule for the new inputs with
  exactly the same output order. A permutation alone is insufficient.
* For existing `Standard.Linked` clients, `Checkpoint.extend_ok` composes
  a successful `d.prepared.start` with a successful `Standard.linkAfter`.
  It yields another start certificate and can be iterated.
  `start_iff` and `source_iff` convert these certificates to and from
  exact file equations. In particular, `source_iff` also requires the
  original preparation equation, including any predicate or real override.

#### Optional mathematical Tuple and Function benchmark

```sh
(ulimit -v 35000000
 LEAN_NUM_THREADS=3 timeout 3600 python3 -B tests/lem/shallow/maybe.py --root shared --out /tmp/shared)
```

The [driver][shared-driver] uses the [original library][whole-pin].
It retains `AST.inputs` and the existing `cert_*` declarations.
`MathHol` and `MathIsabelle` each export a Bool and Basic_classes
cache. Import, for example, `MathHolTuple` for `MathHolTuple.linked`
and `MathHolTuple.exact_link`. Each leaf checks its original preparation
and continuation. The driver audits the axioms of all four
`Standard.linkSources` equations. The mathematical profile selects
full predicates, exact reals, unique description and mathematical
collections. The proofs use Standard's own views and ordering policy.
They establish successful links and leave claim truth and foreign
implementations to separate proofs.

Sample checks at base `20ba1c44cd`, wall seconds / peak resident GiB
per Lean process. These exclude the singleton parse proofs. Setup
saves four batches of up to 32 jobs and finishes the prefix in a
separate module. Each client imports the same prefix on its target.

| Stage | HOL4 | Isabelle/HOL |
| --- | ---: | ---: |
| Plan and four cuts | 209 / 6.3 | 213 / 6.6 |
| Finish prefix | 84 / 18.1 | 80 / 17.6 |
| Tuple | 112 / 20.0 | 103 / 19.6 |
| Function | 92 / 18.7 | 103 / 18.3 |

An unsegmented Isabelle Tuple link on the same compact plan took
117 s / 22.7 GiB. Saving a fifth batch in its own module added
238 s / 11.0 GiB, then finishing took 59 s / 12.6 GiB and Tuple
77 s / 14.5 GiB. More cuts can lower the cost per client while
increasing setup time. Use `--checkpoints SIZE COUNT` to choose how
many batches to save before finishing. The default driver puts all
requested cuts together. The reusable prefix avoids proving the
old link again, but reduction of its exported world can still be
expensive. These measurements used unsegmented declaration layout.

For the unchanged [Num source][num-pin], preparing both mathematical
plans on the quoted AST and certifying them against the full AST took
69 s / 7.2 GiB at base `89a0df6d55`. Directly linking Bool and
Basic_classes on those plans took 105 s / 23.9 GiB for HOL and
103 s / 23.6 GiB for Isabelle. In the earlier HOL probe, Num layout
alone hit the memory limit at 26.4 GiB resident, before job compilation.

### Check and reuse declaration layout

Pass `(layoutSize := 32)` to `Checkpoint.start` or `continueFrom` to
suspend layout at intervals of 32 top-level declarations. Zero (the
default) skips these cuts. The positional batch size still controls
compilation. `lem_cache` handles both kinds of requests. For a large
link, check segments in separate Lean modules and supply their
certificates to `lem_checkpoint`. The [Isabelle client][focused-examples]
imports a polymorphic function, cuts between a signature and its
definition, then proves the assertion that uses it through a nested module.

```lean
def pending := Declarations.take plan.hooks.plan plan.rules.target 2 fuel s main.ast.decls
lem_scope names from pending leaving (fuel - 2) and (main.ast.decls.drop 2)
def checked := Declarations.rescope (first.fileScope_eq registry_ok main.ast "Main") names
def rest := success (traceLayout plan.hooks.plan plan.rules.target (origin main.ast)
  (fuel - 2) names.scope (main.ast.decls.drop 2)) (by lem_rfl)
def full := Declarations.prepend checked rest
def c := continueFrom 1 (lib.cached plan first) main.val (layoutSize := main.ast.decls.length)
lem_checkpoint tail from c using (Declarations.lifted full)
lem_cache result from tail
```

* `Declarations.take_ok` proves equality with `traceLayout` for **any**
  planner, target, scope, fuel, declarations and cut size. It includes
  errors. A nested module uses the original inner layout and counts as
  one declaration. The terminal call checks outstanding signatures,
  families and unavailable defaults even on an empty suffix.
* `lem_scope` proposes a scope and checks its equality together with the
  residual fuel and exact suffix. `names.property` certifies the whole
  segment. Jobs and pre-declaration sites are kept in order.
  `remaining` identifies the outstanding computation. `prepend` needs a
  successful check of that remainder. `take_jobs` identifies any prefix
  of the combined jobs up to the length of the checked segment.
* `Declarations.registry` runs layout only. `Cache.registry_eq` relates
  its result to a **successful typed import cache** on the same plan and
  a priority `Scheduling.Schedule` for those inputs. `fileScope_eq`
  needs equality with the checked exports. `rescope` uses that scope
  equality to transport proof fields. This lets a layout module avoid
  reducing the imported runtime. A registry alone proves no link.
* Use the segment directly at a matching cut, or `lifted` for a terminal
  layout request. `lem_checkpoint ... using` checks the entire request
  by conversion. Compilation still uses the forwarded hooks. Name
  restrictions, scheduling, separation and the original preparation
  equation remain required for a `Standard.linkSources` certificate.

#### Pinned Num and List inputs

```sh
(ulimit -v 32000000
 LEAN_NUM_THREADS=3 timeout 3600 python3 -B tests/lem/shallow/maybe.py --root inputs --out /tmp/inputs)
```

Import [LibraryInputs][large-inputs] from the output directory.
`numbers` and `lists` certify parsing the original three- and
seven-file batches. `num_schedule` and `list_schedule` certify that
they are already in priority order. These facts are target independent.
The driver checks the source hashes, retains `AST.inputs` and the
singleton `cert_*` declarations, and audits the assembled proofs.
`cert_num.parse` checks the independently quoted `fnum`.

Sample wall seconds / peak resident GiB per Lean process at base
`9329cb9492`, with asynchronous elaboration disabled and concurrent
local checks. The second Tuple row uses character chunks and grouped
token reads.

| Check | Seconds | GiB |
| --- | ---: | ---: |
| Tuple parse, previous replay | 17.4 | 3.09 |
| Tuple parse, grouped reads | 8.7 | 1.87 |
| Basic_classes parse | 117 | 4.48 |
| List parse, 44,239 bytes | 488 | 5.27 |
| Num parse, 90,751 bytes | 1,534 | 8.73 |
| Compose both batches, check schedules and audit | 2 | 2.95 |

A separate HOL4 mathematical-profile run prepared the full Num input,
linked Bool and Basic_classes and checked layout of all 1,428 Num
declarations. Five independently saved scopes at intervals of 192
took 121–229 s each, up to 12.70 GiB. The final 468 declarations
took 86 s / 16.56 GiB. Joining the segments and applying the scope
equation took 74 s over two modules. Use `import all` for
`Init.Data.String.Termination` and `Init.Data.String.Modify` when
reducing these scopes.

Compiling the first 16 Num jobs exceeded the address-space cap with
four saved import batches. Saving a fifth 32-job batch reduced the
peak for finishing the imports from 21.28 to 16.43 GiB. The 16 jobs
then passed in 96 s / 18.79 GiB. The complete `compileWith` success
test failed kernel conversion at 122 s / 21.08 GiB. The Isabelle
mathematical plan passed preparation. Neither a whole Num or List
link nor the truth of their claims follows from these checks.

#### Resume a scalar halving check

A later HOL run certified the first 73 Num jobs and located the next
at [`gen_pow_aux`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L366-L375).
The [small power fixture](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Examples.lean)
uses that declaration unchanged after a local nine-declaration prelude.
On this fixture, reduction of the Standard link stops when
`Recursion.NatMatch.halve` compares the divisor to two. The kernel
finds the symbol for `natFromNumeral` but cannot reduce its value
through the equality of type models. The numeral payload also depends
on a transported inclusion.

The [checked client](../../../Silmaril/Logic/Lem/Shallow/HalvingExample.lean)
imports `Silmaril.Logic.Lem.Shallow.Halving` and opens the
`Shallow.Halving` scope. With the certified `files` from the fixture,
it uses the following steps.

```lean
lem_halve cut := Standard.linkFiles .hol files.val
noncomputable def batch := Shallow.success cut.val (by lem_rfl)
noncomputable def linked := Standard.Linked.mk batch.val.1 ⟨_, files.property, batch.val.2⟩
theorem exactLink : Standard.linkSources .hol _ = .ok linked :=
  Standard.linkSources_of_files files.property (cut.property.trans batch.property)
```

[`Halving.halve_iff`](../../../Silmaril/Logic/Lem/Shallow/Halving.lean)
retains rigidity, recovery of the call and verification of the division
operator. `Halving.primitive_eq` reads a symbol through a proved
inclusion at its actual type assignment. If the conversion symbol
has reduced, `Halving.twoOn` uses its scalar model and carrier
equality. If both inclusions are still blocked, `Halving.two` uses
them directly. The kernel checks the exact scalar application and
that plugging the original test back in gives the requested
computation. `cut.property` certifies `request = cut.val`. The remaining
computation must still succeed. A closed compiler batch can be used in
place of the file link.

This command handles one blocked check in a closed expression. Search
follows at most 128 recursor arguments and recognizes the combined
scalar model's natural conversion and numeral payload. A different
reduction shape can defeat the search. The general `Halving.resume`
theorem accepts another proof of the same observation. Use ordinary
reduction when the carriers already agree definitionally.

Build the HOL smoke test with
`lake build --wfail +Silmaril.Logic.Lem.Shallow.HalvingExample`.
For the optional Isabelle run, change the two `.hol` selections in a
copy to `.isabelle`. Both selections certified the source link and the
polymorphic exponent-one equation on the small fixture. This leaves
the full Num closure, its other recursive jobs and its claims open.

[large-inputs]: ../../../tests/lem/shallow/LibraryInputs.lean

[num-pin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem
[shared-driver]: ../../../tests/lem/shallow/maybe.py

[checkpoint]: ../../../Silmaril/Logic/Lem/Shallow/Checkpoint.lean
[checkpoint-thms]: ../../../Silmaril/Logic/Lem/Shallow/Checkpoint/Thms.lean

### Checking the original Maybe import closure

Run the [optional kernel replay][whole-driver] from the repository root.

```sh
python3 -B tests/lem/shallow/maybe.py --out /tmp/maybe-proof
```

The driver fetches [the pinned Lem library][whole-pin] and checks the
SHA-256 of each complete file before quoting its UTF-8 text. To work
offline, pass `--library /path/to/lem/library`. The output directory must
be new. Omitting `--out` uses a temporary directory. The default checks
one module at a time. Use `--jobs` only if memory permits several
simultaneous kernel checks.

The four named inputs are `bool.lem`, `basic_classes.lem`, `function.lem`
and `maybe.lem`, in that order. Each `Input*` module proves the parse at
the original locations. [Whole][whole-plan] uses the common Standard plan
with `some Standard.fullPredicates` and default remaining options. It
identifies the allocated Maybe family by its header and field layout,
using the actual earlier type heads and the plan's realization theorem.
Three truth-table equations relate the excerpt's Boolean functions to
their implementations in the whole file. `reduced` rewrites the native
statements while the target is still abstract. `evidence_of` reuses
this equality for both concrete links. No equality of entire frames
is required. The observation compares the universal denotations of
the selected bodies, including every typed binder.

[Original][whole-proof] provides the following results in
`Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole`.

* `replay` identifies the resulting development with `Standard.linkSources`
  on the complete texts. The parameter `ht` selects HOL or Isabelle.
* `inventory` records 58 obligations, 54 concrete claims and the ordered
  table of selected propositions. The retained foreign sites number 11
  for HOL and 10 for Isabelle. These sites still need backend validation.
* `all_schemas` proves every nonconcrete obligation. `goal` and `named`
  give a lookup certificate and a proof at any key in `keys`. Their
  types and dictionary scopes are those in the table above. None of
  these proofs assumes claim truth or a dictionary law.
* `hol4_valid` and `isabelle_valid` transfer each proof to the image of
  that selection's pinned development, from the empty theory. HOL4
  requires a type-family supply. The transfers use the established
  model-expansion results. They do not certify arbitrary foreign
  printers or independently compiled target units.

For example, set `LEAN_PATH=/tmp/maybe-proof` before `lake env lean`
to use the checked module without reducing the link again.

```lean
module
import Original
open Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole

example : (goal .hol (.inl rfl) ["Maybe", "maybe_map"] (by decide)).Holds :=
  named .hol (.inl rfl) ["Maybe", "maybe_map"] (by decide)
```

The common checker can infer the comparisons in Basic_classes without
generalizing an expanded lambda for every tuple component.
[`tupleMethod?`][tuple-method] requires an unshadowed method of type
`'a -> 'a -> bool` and two whole groups, each repacked as right-nested
binary pairs. It asks the existing backend for prerequisites. The
original body must pass the ordinary mixed definition checks. Failed
or inapplicable hints fall back to general inference.

The driver audits transitive axioms.
The [ground Maybe replay][ground-maybe] covers assertions separately.
The [full native comparison](lem-emitted.md#all-58-obligations-in-the-kernel)
reuses these checked parses and proves all 54 concrete claims of this
same link, together with the four schemas.

#### Replaying with a memory budget

```sh
python3 -B tests/lem/shallow/maybe.py --checkpoints 32 5 --out /tmp/maybe-cached
```

The two numbers specify the jobs per batch and the number of batches
to save. `PrefixHol` and `PrefixIsabelle` each save five cuts.
`CachedHol` and `CachedIsabelle` check the remaining jobs and the
observation together. They derive the success proof for `checked`
from that observation. A new kernel reduction of `checked.val`
still evaluates the suffix. Reusing an established theorem only
requires an ordinary import.

The [Function client][cache-client] imports `CachedHol` with
`import all`, identifies its library with `Whole.linked`, checks the
qualified name and three-parameter scheme of [Function.comb][comb]
with `lem_export%`, and proves its composition equation. Both replay
modes expose the same `AST.inputs`, `cert_bool`, `cert_basic_classes`,
`cert_function`, `cert_maybe` and `Original` proofs.

Sample wall seconds and peak resident GiB per Lean process on
[the benchmark revision][checkpoint-rev], with other checks running.
The direct and reuse columns check the same observation. First use
also incurs the prefix cost. Input parsing is separate and common to
both modes. Basic_classes took 1,011 seconds and 12.5 GiB.

| Kernel observation | Direct (s / GiB) | Build prefix (s / GiB) | Reuse (s / GiB) |
| --- | ---: | ---: | ---: |
| Four Maybe lemmas, HOL | 245 / 32.0 | 622 / 15.4 | 220 / 24.7 |
| Four Maybe lemmas, Isabelle | 236 / 31.4 | 1,313 / 16.1 | 258 / 23.3 |
| Function.comb, HOL | 417 / 31.4 | same HOL prefix | 299 / 24.1 |
| Six-file Maybe_extra closure, HOL | 277 / 32.3 | 614 / 15.4 | 227 / 25.0 |

After building the client, use its equation without importing the
implementation. This check took under two seconds in the same run.

```lean
module
import CacheClient
open Silmaril.Logic.Lem CacheClient

example (δ : Core.TyEnv 3) (f : (δ 1).carrier → (δ 2).carrier)
    (g : (δ 0).carrier → (δ 1).carrier) (x : (δ 0).carrier) :
    comb.apply δ f g x = (f ∘ g) x := by
  rw [composition]
  rfl
```

Add `--maybe-extra` to run the [six-file client][extra-client].
It appends the complete original `assert_extra.lem` and
`maybe_extra.lem` texts and proves that preparation on all six
inputs returns the same HOL plan. It builds **new** cuts for that
input list. The table reports separate measurements of those cuts
and the observation. The client checks them in a single module.
`ExtraClient.replay` certifies `Standard.linkSources` on all six
texts. `equation` checks the qualified lookup and native statement,
then `proved` applies the four-file `named` theorem with
`lem_apply … via`. There are still 58 obligations and 54 concrete
claims. The larger closure retains 14 foreign sites.

The four-file prefix modules occupy about 12 and 13 MiB respectively,
including private declarations. Rechecking the proposed typed code
can be more expensive than running its compiler. In a separate HOL
run, the sixth cut alone exceeded 40 minutes. Start with a bounded
prefix and measure before increasing the number of cuts. A batch
adding the original Tuple file to Maybe exhausted the process memory
limit even with five cuts. These measurements give no bound for
complete List or Num links.

#### Tuple with its own imports

```sh
LEAN_NUM_THREADS=3 python3 -B tests/lem/shallow/maybe.py --root tuple --out /tmp/tuple
```

The [Tuple plan][tuple-plan] uses exactly `bool.lem`, `basic_classes.lem`
and `tuple.lem` at the [library pin][whole-pin]. Use `--root both` to
share the two imported parse certificates with the Maybe replay.
`AST.inputs` still denotes the four-file Maybe batch.
`Inputtuple` exports the singleton parse certificate `cert_tuple`.

For either `.hol` or `.isabelle`, [`Whole.replay`][tuple-original]
proves that `Standard.linkSources` on those literal named texts with
`some Standard.fullPredicates` and the remaining defaults returns
exactly `linked t ht`. It uses the prepared rules, carriers and hooks,
including the default views and ordering policy. Each selection checks
one table of open claims in their declaration frames. `all_schemas`
proves all three by pair reconstruction and the native curry and
uncurry equations under structural equality. The two or three pointed
type parameters and all residual dictionaries are universally quantified.
`hol4_valid` and `isabelle_valid` transport each row to the corresponding
institutional room for the pinned runtime. The HOL4 theorem accepts any
family supply. Both use the existing model expansiveness theorems.
There are 41 obligations per selection. This proof leaves 38 concrete
claims and the 8 HOL or 6 Isabelle foreign sites to separate checks.

With the output directory on `LEAN_PATH`, a client needs only the
public import. The lookup equation checks the qualified name against the
small certified table. It avoids reducing the compiler again.

```lean
module
import TupleOriginal
open Silmaril.Logic.Lem Shallow TupleClaims.Whole
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

example : (curryGoal t ht).Holds := curryProof t ht

example : proposition? (linked t ht).development ["Tuple", "fst_snd"] = some reconstruct :=
  (lookup t ht _ (by decide +kernel)).trans (by lem_rfl)
```

Repeated unifier substitutions under rigid type constructors were
expensive even with short imports. The common solver now keeps unaffected
trees and returns the remaining substitution directly at unbound indices.
[`Unify.sharedLoop_eq`][unify] proves equality with the original loop
for any constraints and budget, including failure and the whole
substitution on success. It requires only decidable equality on rigid
heads. `solve_eq_loop` gives the original variable-count budget.

Sample kernel checks of the same HOL `fst_snd` observation on quoted
ASTs, in wall seconds and peak resident GiB. These exclude literal
parsing. The base revisions also changed between runs.

| Imports before intact Tuple | Original solver | Revised solver |
| --- | ---: | ---: |
| Two short excerpts from `StandardClaims.Tuple.files` | timeout at 340 s / 19.9 | 16 s / 4.5 |
| Complete Bool and Basic_classes | memory limit at 216 s / 29.5 | 209 s / 22.8 |

With the revised solver the three-claim table took 188 s / 22.9 GiB
on HOL and 209 s / 22.8 GiB on Isabelle. The public client above took
under two seconds. The complete three-file replay is optional.
The regular build exercises the solver and both tactic forms on small inputs.

[tuple-plan]: ../../../tests/lem/shallow/TupleWhole.lean
[tuple-original]: ../../../tests/lem/shallow/TupleOriginal.lean
[unify]: ../../../Silmaril/Logic/Lem/Inference/Unify/Thms.lean

[cache-client]: ../../../tests/lem/shallow/CacheClient.lean
[extra-client]: ../../../tests/lem/shallow/ExtraClient.lean
[checkpoint-rev]: https://github.com/hiloopai/silmaril-lean/commit/a22f71c8f6e2fbb64e08d8caeeda35959fa6b917
[tuple-method]: ../../../Silmaril/Logic/Lem/Classes/Adapter/TupleMethod.lean
[whole-driver]: ../../../tests/lem/shallow/maybe.py
[whole-plan]: ../../../tests/lem/shallow/Whole.lean
[whole-proof]: ../../../tests/lem/shallow/Original.lean
[whole-pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[ground-maybe]: ../../../tests/lem/library/structural/MaybeAssertions.lean

### Larger literal files

Use [Shallow.Replay][replay] to split conversion at token and top-level
declaration boundaries. The command produces an ordinary singleton
`Parsed` batch and an exact parse theorem.

```lean
module
import all Silmaril.Logic.Lem.Shallow.Replay
open Silmaril.Logic.Lem.Shallow

set_option Elab.async false
lem_file functions "functions.lem" => "val id : forall 'a. 'a -> 'a
let id x = x"
#check functions.ast
#check functions.parse
```

The optional suffix `using candidate` checks a previously quoted AST.
To share the scanner with a [numbered grammar][grammar-replay] client,
use `lem_scan ts "file.lem" => "…"` in a public section with
`public import` and `import all` of `Shallow.Replay`. It exports the
located tokens and `ts.checked`. Append `scanned_by ts` to `lem_file`
with the same filename and literal. These two equations can be used
with `Certificate.parse_of_items`, which additionally needs a checked
series of grammar items. In ordinary replay, named character suffixes
are checked against the original text. The grouped array lookup identity
holds for every index, including reads beyond the last token.

[grammar-replay]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Thms.lean

Compose singleton batches with `Parsed.append`. The command calls the
shared scanner and parser to propose boundaries. Each block is a kernel
conversion between states of their actual loops, with arbitrary residual
fuel and accumulator. The final proofs check the original byte budget,
EOF, the complete text and all positions. A wrong candidate or boundary
fails the proof. Disabling asynchronous elaboration limits the number of
simultaneous conversions. Individual declarations and the link itself can
still require substantial memory.

[focused]: ../../../Silmaril/Logic/Lem/Shallow/Focused.lean
[focused-examples]: ../../../Silmaril/Logic/Lem/Shallow/FocusedExamples.lean
[replay]: ../../../Silmaril/Logic/Lem/Shallow/Replay.lean

## What the proofs establish

* [`Parsed.basic_ok` and `Parsed.link_ok`][thms] identify the staged
  result with successful execution of the corresponding source linker.
  `Parsed.after_ok` identifies the new development with the result of
  `linkAfter` on the previous development. Each needs the success check
  for that call. Earlier adapters are not rerun.
* `Value.global_eq` relates the native value to the deep global at any
  Core type substitution and carrier assignment. The transport uses
  `Ty.denote_subst`. `Value.apply_eq` gives equal native values for
  aliases with the same scheme and canonical key in the same build.
* `NamedClaim.origin` identifies an active declaration in the inputs.
  `NamedClaim.holds_iff` relates the goal to evaluation of the checked
  body in its original runtime. The linker's `Claim.lowers` relates the
  source to the final Core term. To use a handwritten Lean lemma, prove
  an equation relating the imported function to the handwritten one,
  rewrite the goal, then apply the lemma.

The result concerns the designated runtime and the chosen source rules.
An adapter's justification is relative to those rules. The shorthand `lem_link% files`
installs no extensions. A successful link supplies no claim proof, and
truth in one runtime alone does not establish validity over arbitrary
primitive interpretations.

For a standard link `d`, [`d.signature`][standard-thms] is the pinned
development contract. [`Development.native_iff`][development] gives
the exact named sentence and an equivalence between `.Holds` and
entailment from the empty theory. `Development.adapted_models` proves
that this contract admits precisely the designated runtime. The list
example applies the equivalence in both directions. It uses
[`Standard.linkAfter_continues`][standard-thms] with the certificate
from `Parsed.resume_ok`. Given projections at the same old key,
[`Continues.native_iff`][continuation] preserves proofs and refutations.
The example reuses the proof of `Sequence.empty` after the import even
though `Client.empty` is false. `Continues.claim` guarantees existence
of the new projection.

The original closed contract requires truth for every type interpretation
(`Development.closed_valid`). To transfer a native goal along an arbitrary
institution corridor, `Development.native_target_iff` requires model
expansion. These results do not validate foreign backend implementations.

## Replay and limits

The elaborator runs `Surface.parseFileNamed` to propose a syntax tree.
`lem_parse` checks equality of the entire result in the kernel. The
notation module proves a reusable equivalence by unfolding the frontend
calls that test character membership, string prefixes or string suffixes.
Lean's string laws express these tests on lists of characters. This
covers infix expressions and spaced operator names without expanding
the equivalence proof for each literal. The grammar, tokenization and
file scheduler all come from the common frontend. Keeping the checked
tree as data avoids repeating the parse during link and lookup.
`decide +kernel` checks success and `lem_rfl` submits reflexivity for
kernel conversion. A wrong equation fails at declaration checking.
For linker diagnostics inspect the `.error` of `linkFilesWith` or
`linkAfter` on the parsed inputs.

The macros require closed checks that reduce in the kernel. Large files,
hidden definitions and non-definitional transports can block automatic
replay. Transport of primitive symbols between equal carrier tables
can block evaluation even for Boolean operators. Checking a new datatype
declaration need not make every constructor observation reducible by `lem_rfl`.
The explicit functions accept separately proved success witnesses.
Use ordinary Lean proofs for equations that need reasoning. Literal
imports read no ambient files. The examples exercise small batches with
default heartbeat and recursion limits.

```sh
lake build --wfail +Silmaril.Logic.Lem.Shallow.FocusedExamples +Silmaril.Logic.Lem.Shallow.Examples +Silmaril.Logic.Lem.Shallow.StandardExamples +Silmaril.Logic.Lem.Shallow.TupleClaims +Silmaril.Logic.Lem.Shallow.StandardClaims +Silmaril.Logic.Lem.Shallow.LengthClaims +Silmaril.Logic.Lem.Shallow.MaybeClaims
for part in Defs Notation Thms Examples Standard StandardExamples Manual TupleClaims StandardClaims LengthClaims Batch Checkpoint.Defs Checkpoint.Thms Checkpoint FocusedExamples MaybeClaims.Source MaybeClaims; do
  SILMARIL_REPLAY_MODULE="Silmaril.Logic.Lem.Shallow.$part" lake env lean tools/compiler-explorer/Replay.lean || exit 1
done
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Logic.Lem.Shallow.Checkpoint lake env lean tools/compiler-explorer/Replay.lean
```

[defs]: ../../../Silmaril/Logic/Lem/Shallow/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Shallow/Thms.lean
[notation]: ../../../Silmaril/Logic/Lem/Shallow/Notation.lean
[examples]: ../../../Silmaril/Logic/Lem/Shallow/Examples.lean
[core]: ../../../Silmaril/Logic/Lem/Core/Notation.lean
[linker]: lem-elaboration.md
[comb]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L38-L39
[maybe-type]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L17
[maybe-elim]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L83-L87
[standard-client]: ../../../Silmaril/Logic/Lem/Shallow/Standard.lean
[batch]: ../../../Silmaril/Logic/Lem/Shallow/Batch.lean
[maybe-claims]: ../../../Silmaril/Logic/Lem/Shallow/MaybeClaims.lean
[maybe-source]: ../../../Silmaril/Logic/Lem/Shallow/MaybeClaims/Source.lean
[maybe-laws]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L128-L189
[standard-examples]: ../../../Silmaril/Logic/Lem/Shallow/StandardExamples.lean
[standard]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[development]: ../../../Silmaril/Logic/Lem/Development/Source/Thms.lean
[standard-thms]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[continuation]: ../../../Silmaril/Logic/Lem/Development/Continuation/Thms.lean
[manual]: ../../../Silmaril/Logic/Lem/Shallow/Manual.lean
[lem-manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html
[closure]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Claims.lean
[claim-check]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Check.lean
[joint]: ../../../Silmaril/Logic/Lem/CrossTarget/Thms.lean
[tuple-claims]: ../../../Silmaril/Logic/Lem/Shallow/TupleClaims.lean
[fst-snd]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem#L38
[inline-comparator]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L77
