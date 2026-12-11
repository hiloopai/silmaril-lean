# Checking native interpretations of linked Lem programs

Use [`Standard.VerifiedTargets.Thms`][api] for a development returned by
[the standard linker](lem-standard.md). The entry points take the build in
the second component of `linkFiles` or `d.development` from `linkSources`.
Link separately for `.hol` and `.isabelle`. A directive, carrier choice,
definition or assertion may differ between the two runs.
The [joint checker](lem-cross-target.md) can validate shared names and
profiles. Use its `.hol` and `.isa` developments separately for meaning.

| Question | Evidence |
| --- | --- |
| Which declaration did the linker select? | The active job with its scope, span, original parsed representation and publication. |
| What does the translated term mean? | The checked source history and a representation of the retained instances in one target model. |
| Does an external script denote that term? | [Validate the elaborated expression or claim](lem-emitted.md) against a readback from the actual prover. Extra library assumptions require separate checks. |

## A worked case

The [two-file replay][example] uses [lines 34–40 of the pinned list library][pin]
and a local client. `Examples.consistent` checks the joint signature profile
with `manual := true`. The client defines a polymorphic identity, installs a
datatype and uses its constructor. It specializes `before List.cons` to
Boolean lists. With full substitution, `sample` uses a new primitive and
`prepend` uses an initial one. With the foreign keys retained, the latter
reduces to exactly the Boolean instance of the resolved `List.::` symbol.

| Selected target | Lexical name | Canonical key | Sole foreign printer | Observations |
| --- | --- | --- | --- | --- |
| HOL4 | `cons` | `["List", "::"]` | `::` | `yes` true, `no` false |
| Isabelle/HOL | `cons` | `["List", "::"]` | `#` | `yes` true, `no` false |

The [HOL4 example][hol4ex] supplies an explicit route to `list$CONS`.
Given its declaration at the correct scheme, compatibility is equivalent to
the Boolean instance interpreting `List.cons`. Under standard carriers,
`hol4_prepend` then compares the entire function. Separated type names
suffice for an expansion at that signature. The [Isabelle example][isaex]
constructs the ground slot on Boolean lists independently and proves its
representation. Replacing that operation with one that ignores the head
defeats **every** representation, even with a different list bijection.

```lean
module
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Thms

open Silmaril.Logic.Lem.Standard.VerifiedTargets

example (isa : Bool) :
    selectedTerm (Examples.project isa).development (Examples.body isa) =
      .global (Examples.ref isa) :=
  Examples.retained isa

#check Examples.hol4_prepend
#check Examples.isabelle_prepend
#check Examples.dropped_head
```

The claim examples use canonical components for the other collection
primitives. The `prepend` comparison checks an independent interpretation.
The [native replay](lem-emitted.md) tests infix and prefix uses in a separate client. See the [list site inventory](lem-lists.md)
for the full source hash and the other declarations.

### Continuing the link

The [continuation][continued] imports `List` and introduces `push` as
another spelling of `List.cons`. Its client passes the constructor to a
higher-order function twice, at Boolean and natural number types. Reading
the saved body recovers the canonical key `List.::` twice with different
type arguments. The read fails if an occurrence has no known key.

Use [`Directives.Linker.Output.ofBuild`][output] on the **final** build.
Before backend allocation the HOL4 rename is `prepend`, the Isabelle name
is `::` and the ASCII alternative is `push`. The warning pass reports the
latest message once for the canonical key. All the original foreign jobs
survive. Display names can collide or be bypassed by templates. Keep the
two type instances separate when checking primitive operations.

[`hol4_import_iff` and `hol4_after_iff`][imports] reduce an occurrence in a
qualified HOL4 plan to equality with a public source value at its composed
type arguments. The latter reuses the [incremental linker proofs][append]
when a previous lookup and a new spelling agree on key and scheme.
`Examples.push_check` specializes the result to list construction.
`retain_after` works for either target. Further jobs can enlarge the
selection, so recheck the unfolded term after continuing.

## From a job to a primitive obligation

1. [`termJob_iff` and `classify`][sites] recover exactly the selected
   term jobs. A foreign job has a `Prepared.Printer` certificate in a
   preceding frame. An internal replacement has a lowering and runtime
   equation from `Linked.replacement` or, for an indexed family,
   [`Sized.linked`](lem-directives.md#size-polymorphic-function-representations).
   The source-origin theorem tracks
   the declaration node and lexical block. It makes no byte-level claim
   about an emitted file.
2. `termKey?` resolves the subject in that job's saved lexical scope.
   `retainSites` selects only successfully resolved term keys. Backend
   modules, type and sort sites and unresolved subjects remain in the
   original `foreignSites` list. A missing key never discharges a job.
3. `selectedTerm` unfolds checked bodies up to those keys. Use
   `unfoldTerm` with your own selection to retain additional definitions.
   For a single resolved reference, `instance_sound` checks the final
   symbol and **all** type arguments using a partial reverse lookup.
   `Lem.ToHOL.refs` gives the finite occurrence list, including duplicates.
   Different uses of the same key can require different equations.
4. Apply the backend's independent operation theorem at each required
   instance. A higher-order slot needs the entire function. A partial
   theorem such as agreement only at nonzero denominators requires a
   domain proof at the application or a compatible total completion.
   Unused slots need no operation theorem for this observation.

### Signed rational construction

The [parsed fraction example][fraction] divides embedded integers.
HOL4's `rat_cons` instead abstracts a signed pair. Let `s` be the source
inverse of zero and `t` the target inverse. At denominator zero the
source gives `n * s` and the constructor gives `t`.

| Comparison for numerator `n` and denominator `d` | Exact condition |
| --- | --- |
| Independent choices | `d ≠ 0 ∨ n * s = t` |
| Shared choice `s = t` | `d ≠ 0 ∨ t = 0 ∨ n = 1` |
| Standard's source choice `s = 0` | `d ≠ 0 ∨ t = 0` |
| Entire HOL4 function | `s = 0 ∧ t = 0` |
| Isabelle's fraction interpretation | All signed inputs |

For example, at `n = 1`, `d = 0` and `t = 3`, the shared choice gives
agreement. The source pinned to zero gives a different result.
[`Fractions.compatible_iff`][guard] proves the entire-function test for
the retained reference given a declaration of `rat$rat_cons` at the
translated scheme and the independent signed-pair interpretation in that
model. `hol4_fraction` then compares the interpreted HOL4 term with the
linked source. `zero_model` witnesses compatibility on separated standard
carriers at zero. This construction places no further library constraints
on the model. The [number guide](lem-numbers.md) covers the native
equations and the unresolved HOL4 projection names.

The kernel proofs use the numeric linker with explicit choices and the
original class instance. The [combined Standard tests][fractiontests]
separately run the same parse for both targets and check the selected
identity and sample values. These executable checks give no universal
equation for a successful combined link.

## Mixed histories and model coverage

The [history fold][history] reuses `Elaboration.Extension`,
`Directives.Inline` and [`Development.follow`](lem-development.md).
It preserves the initial vocabulary and each primitive batch. It substitutes
the original equations across installations. Notes and preferences leave
these equations intact. `unfold_eval` works for any key selection and
every admitted model, local environment and pointed type assignment.
`selected_eval` uses the linker's actual `adaptedModel` witness.

With no retained definitions, `residual` has a smaller vocabulary
`Imports e`. The executable `restore` evaluates the residual of every
declaration at its own parameters. `restore_free` and `restore_reduct`
prove both round trips. Arbitrary tables satisfy the ordinary definitions
after reconstruction. Import and installation policies can still exclude
tables. `expands_iff` tests admission of the unique reconstruction, and
`canExtend_iff_inputs` relates this test to the existing backward search
with arbitrary additional requirements on the final model.

For consequence across two policies, `entails_of_inputs` uses a single
reference model for all premises of each candidate model. It requires
`Development.CoversInstances` backwards on the reduced premises and
forwards on the conclusion. `named_valid_iff` additionally requires that
the candidate class contains the runtime so a negative result is witnessed.

## What each backend proves

- [Sorted HOL and Isabelle/HOL][isa] use the existing
  [structural translation and slot representation](lem-targets.md).
  `sorted_iff` reads the original internal HOL term by decoding a
  structurally validated translation of the unfolded term. For
  `Representation.ofAtoms`, supply bijections on the used ground carriers.
  Given independent evaluation of a native term, `slot_iff` converts its
  deep equality with a user constant to the required slot evaluation.
  `isabelle_iff` compares Pure validity with the original open Boolean
  term. `isabelle_expansion` witnesses the native HOL judgment rules at
  every assignment. These are full-function models.
- [HOL4][hol4] uses the existing qualified `Mapping.Annotated` terms.
  Forgetting an annotation must recover the exact unfolded syntax.
  `Mapping.onUses_iff` limits `Compatible` to actual uses.
  `hol4_slot_iff` uses a native operation value and a deep equation at the
  composed substitution. `hol4_value` and `hol4_iff` require standard
  pointed carriers. A named scheme must expose all its parameters. A
  phantom parameter or unnamed primitive can prevent annotation. The
  generated occurrence model is still available.

`definition_job` puts both sides of every ordinary checked definition
in the final frame. `isabelle_law` and `hol4_law` apply to any presented
equation of the indicated shape, including these closed definitions.
Keep the defined key if its named implementation is under test.
A user assertion is never added as an axiom by virtue of its label.

For either backend, `*_named` compares the actual selected claim with the
pinned runtime. `*_observations` characterizes source consequence for
arbitrary premise sets by **represented** target observations of those
source premise models. For HOL4 the converse uses separated type names
and fresh parameters to cover every assignment. `*_borrow` transfers a
target consequence using extra axioms only when each source premise model
at each assignment has a representing expansion satisfying **all** those
axioms together. Canonical expansions give no such guarantee for arbitrary
library theories. These results neither identify the two target selections
nor assert an equivalence with the unrestricted institutions.

## Reproduction

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Standard +Silmaril.Logic.Lem.Standard.VerifiedTargets.Audits +Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Tests'
```

The audit checks the proofs and both literal links with the Lean kernel
and the repository's standard axiom allowlist. No native prover installation
or optional frontend is required for these proof roots.

[api]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Thms.lean
[imports]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Imports.lean
[continued]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Examples/Continuation.lean
[append]: ../../../Silmaril/Logic/Lem/Development/Continuation/Standard.lean
[output]: ../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean
[fraction]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Fractions.lean
[guard]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Fractions/Thms.lean
[fractiontests]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Fractions/Tests.lean
[sites]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Sites.lean
[history]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/History.lean
[isa]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Isabelle.lean
[hol4]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/HOL4.lean
[example]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Examples/Defs.lean
[hol4ex]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Examples/HOL4.lean
[isaex]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Examples/Isabelle.lean
[pin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L34-L40
