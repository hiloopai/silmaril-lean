# Class and instance declarations in a linked Lem file

[Declarations.Standard][standard] checks the issued extension, publication
and original declaration in the lexical scope of a class or instance. Import
`Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard`. In
`Silmaril.Logic.Lem`, use the following with a prepared Standard policy `p`.

```lean
open Classes.Reconstruction.Declarations
open Reconstruction.Expression.Read.Combined

-- Requires Reconstruction.Expression.Read.Combined.Guarded.
def withClasses {t} (p : Standard.Prepared t) :=
  Guarded.reader p (installReader p) 512
```

An existing `Whole.ReaderAt` can use `reader.union (installReader p)`.
`ReaderAt.covers` requires success at **every** scheduled job. To examine
one job use `scheduled? linked site`. The [value adapter][values] handles
ordinary dictionary-abstracted definitions and replacements separately.

With a larger policy `r`, pass the actual component
`i : Elaboration.Component p.rules r p.types` and proposal hooks to
`installReaderWith p i (hooks := hooks)`. It plugs into
`Reconstruction.Whole.Bundle.ofInstall` or `Guarded.readerWith`.
`scheduledWith? p i source site (hooks := hooks)` returns the individual
certificate at the preceding scope. `standardWith?` also works on a
single extension. The declaration fuel defaults to 512 independently
of the budget for definitions and claims. The hooks default to
`p.adapter r i`.

## What gets checked

Lem [checks all the methods][source] with the header prerequisites in scope.
It rejects missing, repeated and ill-typed methods. [Backend conversion][filter]
filters fields for the selected target. The order of the written instance
bindings can differ from the order of fields in the class.

* For a class, `Registration` checks the source fields, selected methods,
  publication including aliases, fresh selectors and the class note. A class
  has no expression operands. Its equations still specify every selector.
* For an instance, `Factory` checks the original head and requirements, the
  overlap report, the note and the addition of one fresh factory. The reader
  opens its exact prerequisite binders and nested pairs, including the Boolean
  tail of an empty dictionary.
* For either form, the new note must contain the checked declaration
  details and precede the unchanged earlier notes of this component.
  `requires_note` excludes coverage if a competing handler leaves that
  log unchanged. Inclusion of the rules alone does not authorize a job.
* `Factory.written_once`, `Factory.active_once` and `Field.slot_none` relate
  source positions, original fields and retained dictionary slots. Binding
  focus extracts the original expression from its parameter and annotation
  wrappers. An active method must emit exactly its saved term. Qualified
  references carry separate or indexed selections from the preceding factory
  table. Neither an ordinary global nor an inline reference may bypass those
  selections.
* An omitted method has no runtime equation. `Inactive` carries a complete
  tree in the private checking signature and evidence of dictionary insertion.
  `Inactive.denotes` gives uniqueness **for each** supplied interpretation of
  private symbols and standard data operations. The other omission rule checks
  the full method in the live vocabulary. Neither route adds a private symbol
  to an admitted model.

Each [operand plan][defs] uses one context with polymorphic type parameters.
`covered_iff` and `matched_iff` identify when a declaration certificate
exists. The additional `law` identifies the exact operand trees chosen by
the reader. It does not license arbitrary trees with the same types.

## What follows in a model

The [semantic interface][thms] separates the equations stored by the linker
from their source reading.

| Result | Hypotheses and conclusion |
| --- | --- |
| `Evidence.equations`, `Factory.equation` | Every admitted model satisfies the stored definitions, including the entire dictionary. |
| `Method.lowers`, `Method.agrees`, `source_equations` | At the original scope, the focused operand has licensed lowering. For standard data and list operations and the language basis below, the selectors project their fields and the factory returns the source method values at **every** type and prerequisite assignment. One choice of source trees works for all such models. |
| `interprets` | The installation law implies `interpretation` in every admitted model. This packages the unconditional stored equations and conditional source reading on the exact chosen trees. |
| `Evidence.no_primitives`, `bijective`, `Evidence.unique` | The extension introduces no primitive batch. For any policy the reduct is bijective. Each admitted preceding assignment satisfying the source hypotheses has exactly one admitted extension satisfying the source equations. |
| `Evidence.designated`, `scheduled` | The designated runtime satisfies the hypotheses. In a final admitted model, use the reduct through the actual suffix and discharge the hypotheses at the original site. |

The class-call vocabulary needs no further primitive law. The inline
vocabulary requires the preferred [inline equations][inline] of that scope.
The literal vocabulary requires the installed scalar carriers and primitive
table. The reader tries each before using the [combined lexical
reader][combined] for methods mixing calls, literals, patterns, inlines,
records or other supported forms. `Factory.aligned` identifies the
combined reader's class inventory with the one used for the original
header and method slots. Hook proposals must reconstruct the saved term.

For the combined case, `Language.Basis` requires the prepared carriers
and realization of the source operations in the **preceding** model at
all type assignments. `Language.runtime` proves this condition for the
designated interpretation using `Combined.Under.realizes`. No equation
for the new factory is part of that premise. Unsupported syntax, missing
symbol comparison or exhausted fuel can still cause a decline. Failure
does not refute a declaration. Selection is frozen here. For backend re-lookup, see
[checking the original scoped calls][reselection] and [semantic
coherence when the choice changes][coherence].

## Admission and target models

Import [Declarations.Admission][admission] to use
[Standard.Denotation.Whole][joint]. In `Silmaril.Logic.Lem`, the two
compositions below retain the same ordinary expression and claim reader.

```lean
open Classes.Reconstruction.Declarations
open Reconstruction.Expression.Read.Combined
open Standard.Denotation.Whole (unionReader valueReader fresh_at)

def classesOnly {t} (p : Standard.Prepared t) :=
  Guarded.reader p (classReader p) 512

def withSpecifications {t} (p : Standard.Prepared t) :=
  Guarded.reader p (unionReader (inputReader p Development.freshReference)
    (valueReader p (fresh_at _)) (fun _ h k _ => (not_values h k).elim)) 512
```

* `input_iff` characterizes the check on **all permitted inputs** for
  an installation. The interpretation requires the exact source trees
  as well as the equations above. To recover matching from this check,
  the proof expands the designated preceding model even under a policy
  rejecting every fresh primitive batch. Equality of computed values
  alone does not certify source identity.
* `class_input_iff` applies to the union with qualified values. Source
  declaration forms make the authorizations disjoint, including cases
  where the operands have identical types or counts. `class_inputWith_iff`
  also covers a custom qualified profile, such as
  `Classes.Reconstruction.Whole.Lexical.profile`. Its qualified
  equations require realization of that profile in the preceding model.
* For `classesOnly`, use `class_batch` on whole-file readiness.
  `no_batches` proves from the actual schedule that the extension
  introduced no primitives. Reduct is bijective for **every** policy
  and initial contract. Standard's `assignment` and `Justified.joint`
  give a unique permitted table for each admitted starting model.
  The latter requires a model-expansive equation compiler and gives
  one target model realizing the entire schedule. Uniqueness concerns
  the table. `class_target` specializes this result to the designated
  input and discharges the source method hypotheses at each site.
* The broader composition uses `freshReference` for Standard's
  specification check. For other policies, supply its required
  `ReferenceAt` law. A batch with primitive installations needs its
  own expansion argument.

### Signed values and supplemental policies

Import [Whole.Models][models] and [Whole.Under][under] from the class
value adapter as well as `Declarations.Admission`. This composition
uses the same component and hooks throughout.

```lean
open Classes.Reconstruction.Declarations
open Reconstruction.Expression.Read.Combined
open Standard.Denotation.Whole (unionReader)

def withSignedValues {t} (p : Standard.Prepared t) {r : Elaboration.Rules}
    (i : Elaboration.Component p.rules r p.types)
    (hooks : Elaboration.Hooks (some r) p.types) (P : Development.InstallPolicy)
    (fuel := 256) :=
  Guarded.readerWith p i
    (unionReader (inputReaderWith p i P (hooks := hooks))
      (Classes.Reconstruction.Whole.withSignatures P
        (Classes.Reconstruction.Whole.Under.install p i fuel (hooks := hooks)) fuel)
      (fun _ h k _ => (not_signed h k).elim))
    fuel (hooks := hooks)
```

`not_signed` proves disjoint authorization from the original declaration
forms. `signed_no_batches` proves absence of new primitives when every
installation is a class, an instance, a constrained reservation or a
qualified definition. Each admitted preceding model then extends uniquely
under any installation policy. More generally, `runtime_target` takes a
schedule justified under the pinned policy and a model-expansive equation
compiler. It gives one target model satisfying the history and installation
meanings, with source agreement at every recovered class or instance,
even if the history includes primitive batches. This last theorem fixes
the initial model to the designated interpretation.

## Replay and limits

The [two-file example][examples] permutes and hides fields, supplies a local
prerequisite in a polymorphic default and uses a concrete instance from an
import. The [three-file client][tests] uses the combined expression reader on
both targets. Its four claims evaluate to `[true, false, true, false]`.
A different, well-formed class call agrees on both Boolean inputs but fails
the check against the issued factory.

The [admission client][admissiontests] imports the same two files and
adds `let read x = test x`. The kernel checks all six class and instance
jobs, the inferred one-dictionary value and two claims. In each of the
internal HOL4 and Isabelle/HOL institutions one model solves the
equations, agrees with the retained source methods, satisfies
`Use.a` and falsifies `Use.b`. The input table theorem also allows
arbitrary admitted preceding models. These results concern the
institutional equation compilers. They make no assertion about an
external prover or printer.

The [supplemental client][supplemental] links two source files with two
copies of the same policy. The kernel checks all ten HOL4 or nine
Isabelle jobs with the active component. The second copy declines every
job in this example. It cannot authorize the default instance at any
fuel. The default's Boolean match calls a method via a prerequisite.
The HOL-only inline changes this call while the direct Boolean instance
call stays true. In each selected link one internal target model agrees
with the original method and gives the following assertion results.

| Selection | `Client.direct` | `Client.yes` | `Client.no` |
| --- | --- | --- | --- |
| HOL4 | true | false | false |
| Isabelle | true | true | false |

### Original class tests

The [pinned theorems][pinned] cover **every class and instance** in two
existing links on both selections. The test roots are unchanged. The
imports are reduced to the required numerical declarations.

| Theorem | Link | Class and instance jobs, including imports |
| --- | --- | --- |
| `Pinned.classes2` | [Classes2][count] with the [binary fold supplement][binary] | 10. All five Count instances retain `to_num` at slot 0, including the polymorphic tree and the nominal patterns. |
| `Pinned.classes3` | [Classes3][upstream] with [Standard and the imported client][target] | 4. Slot 0 is `method_all`. Slot 1 is `method_hol` or `method_isa`. Both remaining bodies are checked and have no slot. |

`Examples.observedWith p inc hooks source` returns one row per class or
instance from the original schedule. An outer `none` means a decline.
An inner `none` means a checked omission. `Examples.evidenceAt` uses
success of all rows to recover the actual typed method trees at any of
those sites. The [regression][tests] derives acceptance by
`Whole.Bundle.classesWith` and agreement in the final designated model
at each site. The arbitrary-model hypotheses of `scheduled` still apply.
These results leave other kinds of jobs to their own contracts.

### Reducing overloaded numerals in the kernel

The scalar table and the prepared carrier table agree extensionally.
Transporting the entire embedding across that equality can block
comparison of the symbols for the payloads in `if x then 0 else 1`.
[Replay][replay] uses the [Map reader's embedding][embedding], which
stores the equality in the proof attached to each symbol. `imports_eq`
and `convert_eq` identify the two presentations, including conversion
errors. The original class converter still selects the dictionary.

For kernel reduction, compose `Replay.adapter p` with the same
supplements. `Replay.adapter_eq` gives equality with `p.adapter` as
functions, for every containing policy and component. On the reader
side `(Replay.read p inc hr hd f s d pub fuel hooks).property` gives
equality with the complete `standardWith?` result on the given
extension. The [pinned proofs][replayproof] transfer the resulting
rows along the original file equations. Standard dispatch is unchanged.
Other carrier transports can still obstruct direct reduction.

```sh
root=Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
make check CHECK_TARGETS="+$root.Tests +$root.AdmissionTests +$root.SupplementalTests"
for f in Silmaril/{Logic,Proofs/Logic}/Lem/Classes/Reconstruction/Declarations/*.lean; do
  m=${f%.lean}
  lake env leanchecker "${m//\//.}" || exit 1
done
```

For the larger [corpus check][corpus], set `LEM` to a clean checkout of
[reMs Lem][upstream] at the revision below. The driver links the ten unchanged
files of Map and its imports with the mathematical Standard profile. It compares
the ordered class and instance sites with the input and rejects any failed
read. Each target has **17 classes, 153 instances, 225 retained methods and
19 omitted methods**. This is executable readback. It neither forces the
mathematical operators nor proves other jobs or the library claims.

```sh
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --exit-code HEAD -- library
lake build --wfail +Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard +Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
dir=$(mktemp -d)
export LEAN_PATH="$dir:$(lake env printenv LEAN_PATH)"
for name in library/numbers standard; do
  f=tests/lem/$name/Logical
  mkdir -p "$dir/$(dirname "$f")"
  lean -DwarningAsError=true -o "$dir/$f.olean" "$f.lean" || exit 1
done
lean -DwarningAsError=true --run tests/lem/classes/Declarations.lean "$LEM/library"
```

[standard]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Standard.lean
[combined]: ../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Thms.lean
[models]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Models.lean
[under]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Under.lean
[supplemental]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/SupplementalTests.lean
[admission]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Admission.lean
[admissiontests]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/AdmissionTests.lean
[joint]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean
[reselection]: lem-classes.md#re-selection-at-the-original-scoped-calls
[defs]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Thms.lean
[examples]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Examples.lean
[tests]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Tests.lean
[pinned]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Pinned.lean
[replay]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Replay.lean
[replayproof]: ../../../Silmaril/Proofs/Logic/Lem/Classes/Reconstruction/Declarations/Pinned.lean
[embedding]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Schemas/Maps/Model.lean
[binary]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Classes2/Examples.lean
[count]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes2.lem
[target]: ../../../Silmaril/Logic/Lem/Classes/Adapter/TargetValues/Thms.lean
[values]: ../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Thms.lean
[inline]: ../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Inline/Thms.lean
[coherence]: lem-instance-coherence.md
[corpus]: ../../../tests/lem/classes/Declarations.lean
[source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3371-L3498
[filter]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L327-L420
[upstream]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes3.lem
