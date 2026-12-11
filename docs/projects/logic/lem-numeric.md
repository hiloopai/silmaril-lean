# Symbolic lengths and vector expressions in Lem

[Numeric](../../../Silmaril/Logic/Lem/Numeric.lean) checks a length-polymorphic
body once. A caller can specialize it at any natural-number assignment that
satisfies its ranges. Ordinary type parameters remain polymorphic in Core.

```lem
val head : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
let head v = v.[0]
```

Here the type of `v` contains both a type variable and a length variable.
The range proves that element zero exists. At width zero specialization fails.
At width two the resulting Core scheme still quantifies over the element type.

## Reading the original vector syntax

[`Numeric.Source.Meaning.Vectors`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Defs.lean)
is a `Reconstruction.Expression.Forms` profile. It types the original
bit, ordered literal, index or half-open slice with an independent
element lookup on finite functions. A `Position` witnesses a lexical
length at the current assignment. The bounds are strict for indexing
and inclusive for the end of a slice, including empty slices at the end.
The ordinary file checker uses the closed profile.

For `o : Numeric.Adapter.Operations T w r`, combine
[`Vectors.proposer o.vec.hom`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Read.lean)
with other proposers using `Read.Proposer.sum`. Pass the combined
`.step` to `Read.read` with the original RHS and the saved term.
The proposer checks the exact primitive and all type arguments at each
operation, then leaves the ordered children to the combined reader.
`Vectors.ready` adds no premise because the tag contains all positions
and bounds. The numeric basis compares its anonymous symbols using
`Vector.symbolEq_iff`. An opaque or different head can cause readback
to decline. Standard's scalar bit primitive requires the scalar profile.

[`Vectors.licensed` and `Vectors.realizes`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Thms.lean)
compose with the other profiles. The first uses the installed numeric
policy, the second any model including `Vector.model T`. Ordinary
constructors use the common data and list laws in `Read.Result.eval`.
Conversely `Vectors.observed` derives the source tag and its open value
from a checked `Adapter.Step`. `Vectors.installed` transports this
equation along a fragment map when the step holds in the reduct and
the children match the original terms. Neither theorem requires the
parent to be the canonical emitter. The [regressions](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Tests.lean)
read actual saved definitions on both targets and reject a wrong index,
a wrong bit and swapped elements.

## Source typing and meaning for an entire family

[`Meaning.published`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Public.lean)
connects a Standard link to the original RHS. Supply an installation job
for a plain binding publishing a family, the decomposition by `bindingRhs`
and resolution of the exported spelling to that binding's key.
`publicSource? d path` retrieves an RHS with this proof by looking up
the public key and scanning the original jobs. An external symbol
without a definition does not suffice.

* [`RHS`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Family.lean)
  keeps the physical RHS and a common intrinsic tree for **every**
  admitted assignment. It also requires a nonempty domain. Each
  tree works for all ordinary type assignments and local values.
  `admitted_iff_source` identifies its exact erasure with the
  extrinsic `AdmittedTyping` judgment. This equivalence concerns
  assignment-wise typing. It does not assert completeness of symbolic
  inference or uniqueness of a tree.
* [`Position.repeated` and `admits_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Ranges.lean)
  connect slots to unambiguous names. The variable lists are duplicate-free
  in checked specifications. Repeated occurrences agree, and admission
  checks every written equality and lower bound. `qualified_admits_iff`
  preserves the same ranges under the dictionary prefix.
* [`read_plain` and `read_qualified`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Preservation.lean)
  reconstruct open trees by induction on `LowersIn`. Ordinary forms
  use the common tree. Numeric forms use the same vector profile,
  [specialized scopes](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Scope.lean)
  and [resolved references](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/References.lean).
  Type conversion transports along equal erasures. Pattern bodies
  inherit the ordered captures of total vector patterns. A method
  uses the shared [class arguments](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Dictionaries.lean)
  with selected factories and typed lexical dictionary slots.
  `Methods.value_iff` identifies its value with the unique
  `Classes.Denotes` result in any interpretation. A numeral reads the visible conversion
  dictionary. The proofs derive availability from the checked uses.
  Forwarding retains the original spine and the unchanged full family.
* [`Reads.lower`, `plain_targets` and `qualified_targets`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Targets.lean)
  identify Core evaluation and both induced target interpretations
  with source meaning. These compilation laws use inclusions of the
  data and vector primitives. Standard supplies the data law for
  qualified bodies. The whole-function equations abstract over every
  class dictionary in the declared order. They concern the embedded
  target models. They do not certify text emitted by a foreign printer.

For an ordinary call, [`Instances.proposer w ns`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Calls.lean)
composes with the vector proposer. It matches the entire specialized
scheme before type substitution, rechecks the ranges and compares the
actual symbol and every argument. A caller can supply a size candidate
when inference is incomplete. The family comparator distinguishes
phantom sizes with identical erased types. Missing symbol comparators can prevent
executable readback. `Instances.of_call` recovers the exact symbol
from a certified call independently of that search.

For a public definition, take `i := Read.Mixed.standard d` and use
[`withFamilies i ps ns fuel`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Standard.lean).
It extends the common [mixed reader](lem-expression-reader.md)
with admitted references. Pass its `.step` with `code i ps` and
`ready i ps` to `Read.definition?`. For a proof of lowering,
`licensed` also needs `Adapter.Calls` (obtained from inclusion of
the numeric policy). `realizes` gives the model law for
`Read.Definition.denotes`. Each pattern arm is checked in its own
lexical context, including calls under vector operations.

For marked families use
[`Meaning.Constrained.proposer i ns`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Constrained/Read.lean)
with the installed `Adapter.Constrained.Site`. Combine it with the
other proposers by `.sum`. The saved head type suggests a specialization.
Recheck ranges, lexical resolution, every original operand key, the
installed factory table and the entire implicit dictionary application.
Only the written operands become children. Unknown grouping of a local,
ambiguous partial application or unresolved width can prevent readback.
`Constrained.licensed` uses the qualified policy inclusion.
`Constrained.realizes` uses the data law for dictionary projection.
`Call.evidence_unique` includes nested factories at the same operand
keys. The [regressions](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Constrained/Tests.lean)
interpret a slice and distinguish flat and nested tuple instances
across imports and an ASCII alias. Exchanging their terms fails even
though both tuple types erase to the same carrier.

The [kernel examples](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/FamilyTests.lean)
recover the nonlinear matrix binding and a qualified family with
`''w = ''n + ''n` and two positivity bounds from both Standard
selections. Pinned Lem accepts the latter with `-ident` and `-isa`.
Its HOL printer reports an unimplemented numeric-variable case.
The [mixed readback tests](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/CallTests.lean)
use a module alias and an ASCII spelling. They reject another family
with the same value, a different admitted width and an inadmissible width.

The [offset examples](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/MixedTests.lean)
interleave all three forms. Both pass executable Standard readback
on both targets. One passes the slice to the family. The other
recovers a hidden size from `''w = 1` to choose between two elements.
For the latter, the kernel reduces the same original file with the
two sufficient policies and explicit vector carriers. Its direct
meaning and both induced target readings compute `n - 1` for every
natural input, including zero. Pinned Lem accepts both with
`-ident -i library/num.lem` and emits Isabelle text, but leaves
vector syntax in the output. Its HOL printer fails on numeric
variables. These tests do not rely on either printer.

```sh
lake build --wfail Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests \
  Silmaril.Logic.Lem.Numeric.Source.Meaning.CallTests \
  Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Tests \
  Silmaril.Logic.Lem.Numeric.Source.Meaning.MixedTests \
  Silmaril.Logic.Lem.Numeric.Source.Meaning.FamilyTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Source.Meaning.FamilyTests
```

## Whole files and primitive assignments

[Numeric.Source.Whole.read?](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Read.lean)
is the installation callback for [whole-source reconstruction](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Read.lean).
Given a Standard plan, equality of the active rules and the checked
installation, it recognizes a pending family specification or a plain
binding publishing a family. It returns proof of a matching installation
at the **actual extension**. `read_iff` characterizes refusal. The
callback inspects the declaration and publication without enumerating
sizes or running inference again. The intrinsic trees exist in the proof.
They are not a serialized output of the callback.

Use `reader plan` for files with these installations and ordinary saved
expressions. To keep the expression handlers of a combined reader `r`,
use `r.union (reader plan).install`. At fixed carriers, use
`r.union ((reader plan).atTypes plan.types).install`.
[Reader unions](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Union.lean)
retain the chosen component's plan, trees and equation. `Ready.includeIn`
also allows a custom containing contract. Other declarations, including
class and datatype allocations, need their own contract. For a policy
supplementing Standard, [`of_standard`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Thms.lean)
takes a local Standard rule at the two actual frames. `of_rule` takes
either numeric declaration rule directly.

* A [specification](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Defs.lean)
  retains the exact pending signature, ASCII alias and class note transition.
  Its law identifies admission with the conjunction of all written ranges.
  No expression is written here. A promise alone need not be satisfiable.
* `contract_domain` identifies the definition's full index type with
  the admissible assignments of the pending scheme and proves it inhabited.
  `impossible` excludes every covering plan for an inconsistent promise.
  A witness proves existence only. The trees quantify over the entire domain.
* [`open_body`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Opening.lean)
  works on the symbolic derivation before erasure. This handles numeric
  annotations and successive vector captures, which need not expose the
  whole body in one ordinary lambda step. `Header.close` gives the original
  function from the tree for precisely the expression after the equal sign.
  For a contracted forward, `Prefix.recloses` abstracts just the written
  header arguments. Inner lambdas and any unapplied suffix remain in the
  value of the operand.
* [`Clause.equation`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Models.lean)
  recovers one binding and its equation at the chosen operand trees.
  `Binding.computes_iff` identifies the necessary and sufficient restriction
  of a candidate output model to the published family symbols.
  `Binding.reference` proves agreement in the checked runtime.
  `Binding.unique` proves existence and uniqueness of the fresh table
  under `Development.primitives (g.supplies ys)` for **any** incoming
  symbol assignment on the prepared carriers. Closed numeral dictionaries
  remain available, and `dictionaryEquiv` abstracts all required dictionaries.
  This result concerns the single family fragment. An independent policy
  admitting other tables does not automatically enforce this equation.
* `Models` evaluates the chosen installation in a candidate interpretation
  and its reduct along the issued homomorphism. `Matches.pinned` applies
  after any suffix with fixed initial imports and the pinned policy.
  It uses the existing singleton model theorem for that history.

The [tests](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Tests.lean)
prove batch coverage on both selections for an imported forward through
a module alias and an ASCII name, two qualified clients with ordinary
and structured binders, and an imported nominal constructor applied to
a captured vector suffix. The certificates include the original class,
instance and datatype jobs through unions with their respective readers
on the prepared carriers. The qualified pattern binds
a variable-width middle and indexes it under a positive lower bound.
For a structured numeric parameter,
[`captureDomain_eq`](../../../Silmaril/Logic/Lem/Numeric/Source/Thms.lean)
proves that using constant functions for the two singleton vector
arguments preserves the entire symbolic type. This lets the kernel
reduce the captured scope of a vector type imported via list lookup.

[Pinned Lem][lem] accepts all four with `-ident` and `-isa`, with a
pattern compilation warning on both captures. Its HOL printer reports
an unimplemented numeric-variable case. Its identity checker accepts
the contradictory promise `''n = 0, ''n >= 1`. The tests prove that
the parsed conjunction is unsatisfiable and that Standard refuses
the definition on both selections.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Source.Whole.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Source.Whole.Tests
```

### Which primitive inputs preserve a family?

An ordinary definition produces an equation. A numeric definition
installs a table, with a separate symbol for each admitted size
assignment. Solving the ordinary equations alone leaves these primitive
inputs open. The following results apply to the actual extension and
its canonical family keys.

* [`ReferenceFamilyAt P k`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Defs.lean)
  requires a batch advertising `k` to preserve the prepared carriers
  and the reference interpretation along that family's inclusion.
  [`family_reduct`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Thms.lean)
  transports that table through the history when `k` was initially
  absent. Both `pinned` and `freshReference` satisfy this condition.
  In a complete Standard link, `forwarded_at` proves agreement for
  an unsigned forward with no free size annotations if the policy
  preserves the original and the new key.
* For a fresh key with a reference assignment and matching source
  trees, `Binding.reference_iff` characterizes when the equation
  holds. The direct source function on the candidate's preceding
  table must equal its value on the runtime table. This criterion
  compares entire functions, including type and dictionary arguments.
* [`Matches.input` and `pinnedReader`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Standard.lean)
  use Standard's [input law](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Defs.lean).
  A promise preserves the written domain at any carriers. A binding
  requires the source equation on the actual trees. `pinned_iff`
  gives the converse using the admitted runtime on fixed imports.
  `pinned_site` applies to numeric jobs even in a mixed link with
  other jobs outside the reader's coverage.
* [`Scheme.equations_iff` and `comparison_iff`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Equations.lean)
  characterize the table by a possibly infinite schema of equations
  in a single target model. `comparison_at_iff` observes one size
  assignment at every type assignment. These results use the existing
  `Development.Target.EquationCompiler`. They add no implicit
  equations to the compiler's finite output.

For ordinary saved expressions that specialize a family,
use [`Clients.reader p bundle.install`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Clients.lean)
with `bundle := Reconstruction.Whole.Bundle.standard p`.
`readerWith` accepts a Standard component in a larger policy.
These readers retain the supplied installation callback. Each explicit
operand can use the guarded Standard forms or either family proposer.
For a plain call, `Meaning.Instances.proposer` checks that any size
hint passes the constraints and identifies the exact symbol.
[Qualified calls](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Clients/Qualified.lean)
use `Meaning.Constrained.proposer`. Both the class inventory and
the qualified family table come from the preceding world through the
same Standard component. The proposer checks operand groupings,
dictionary selection and the emitted application. The local
realization proof needs the data primitives for dictionary projection.

The [two-file example](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Example.lean)
imports `Size.head`, forwards it as `Use.copy` through a module alias
and specializes it at width one as `Use.sample`. The ordinary equation
list contains precisely the key for `sample`.
[The kernel tests](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Tests.lean)
reject a width-two hint and prove two results in the HOL4 and
Isabelle/HOL models.

1. With fixed initial imports and pinned batches, one model satisfies
   the whole history, all three numeric installation laws and the
   forwarding comparison at every positive width.
2. Start the client with the width-one Boolean function of `Size.head`
   complemented. A model with fresh reference assignments solves the
   client equation and falsifies the forwarding comparison at width one.
   This changed import is outside the pinned history of the first file.

The kernel tests also give `sample` a separate `val` at width
`(0 + 1)`. A singleton [length argument](../../../Silmaril/Logic/Lem/Datatype/Template/Defs.lean)
reduces to a constant function even under a binder.
`lengthArgs_eq` proves that the substitution agrees with the
original list at every position.

In [`basic_type.lem`][fixture], `test16` calls `test11` on an
argument annotated `vector bool 8`. The [positive-test checkpoint](lem-positive-tests.md)
uses `Clients.reader p (Reconstruction.Whole.Bundle.standard p).install`
on the intact link. In isolation, the same two lines have kernel
proofs that both selections read every job and that a width-seven
hint fails. With explicit vector carriers, `test11` returns its
input at every natural width. Both induced target readings of the
saved `test16` return their input for every `Fin 8 → Bool`.

Pinned Lem accepts these examples with `-ident` and `-isa`.
Its HOL printer fails on numeric variables.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Tests
```

### Mixed class and numeric inputs

[`WithClasses.reader p`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Classes/Defs.lean)
combines the numeric installation reader with the class, instance
and qualified-value reader. Other installation kinds need additional
contracts. [`disjoint_classes`](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Inputs/Classes/Thms.lean)
separates the contracts by declaration form and publication.
`WithClasses.input_iff` equates their pinned input law with a match on
the same plan and trees. `WithClasses.justified` uses a matching
batch to justify each installation for every admitted final model.
The [class laws](lem-class-declarations.md#admission-and-target-models)
retain their method-language and primitive interpretation conditions.

The [mixed tests](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Tests.lean)
specialize both versions of `Client.ok` at width three with the imported
Boolean instance. The kernel checks the three files, including the
ordinary equation for `Use.sample`. With fixed initial imports and
pinned primitive batches, the input table is unique. One HOL4 model
and one Isabelle/HOL model each solve the ordinary equations and
satisfy the installation laws for the entire history. The families
range over every admitted width and dictionary.

A fourth file exercises literal operands. The executable checks
read all jobs and compare three Boolean results. Both clients return
false when the first element is false. When only the middle element
is false, the plain client returns true and the structured client
returns false. These three observations have no kernel proof here.
Pinned Lem accepts all four files with `-ident` and `-isa`, with
the pattern warning for the structured client. Its HOL printer
reports the same numeric-variable failure as above.

## Symbolic types and length solving

[Numeric.Ty n k](../../../Silmaril/Logic/Lem/Numeric/Defs.lean) puts
[Core.NumExpr](../../../Silmaril/Logic/Lem/Core/Families/Defs.lean) in every
numeric slot of a nominal head, including nested applications. The two
indices count type and length parameters. `Scheme n k` quantifies both at
rank one and carries equalities and weak inequalities. `Ty.erase` evaluates
length syntax and retains the head, numeric values and type arguments.

The [specialization laws](../../../Silmaril/Logic/Lem/Numeric/Thms.lean)
hold for arbitrary substitutions. `Scheme.specialize?_subst` equates staging
through open numeric expressions with direct specialization, including failure.
`Ty.erase_subst` also handles simultaneous type substitution. For any
`Core.TypeModel`, `Ty.denote_erase` and `Ty.denote_subst` preserve the entire
pointed interpretation. The [source admission theorem](../../../Silmaril/Logic/Lem/Numeric/Source/Thms.lean)
equates successful specialization with truth of all the named source ranges
under the supplied environment. It requires a `Source.SpecifiesIn` derivation in the lexical namespace.

The [solver](../../../Silmaril/Logic/Lem/Numeric/Solver/Defs.lean) uses Lean's
commutative ring normalizer over signed differences. Each variable denotes a
natural number. A polynomial with nonnegative coefficients is nonnegative.

| Operation | Guarantee on success |
| --- | --- |
| `proves cs (.le a b)` | For every assignment satisfying `cs`, `a ≤ b`. Equality requires both directions. |
| `compatible cs a b` | The erased Core types agree for every such assignment, including all nominal slots. |
| `width? cs start stop hint` | The hinted or synthesized polynomial is the unique natural width satisfying `start + width = stop`. |
| `factor? cs stride total` | The stride is positive. At every admitted assignment the inferred count is the unique natural solution of `stride * count = total`. |
| `solve? cs eqs` | Each pair relates a callee size to a caller size. At every admitted caller assignment, the returned polynomials evaluate to the unique solution of **all** pairs. |

### Combining declared ranges

```lem
val pick : forall 'a ''i ''n ''w. ''w = ''i + ''n, ''n >= 1 =>
  vector 'a ''w -> vector bool ''i -> 'a
let pick xs pos = let part = xs.[''i .. ''w] in part.[0]
```

The second vector fixes the offset at a call. The equation gives the
unannotated local slice width `n`. The lower bound justifies reading its
first element. Together the two premises also justify the direct access
`xs.[''i]`. A callee expecting width `i + n` can recover its missing
summand from the caller's equation. A weak bound `w ≥ i + n` alone
does not identify the width of this slice.

For a goal `a ≤ b`, first test the signed polynomial `b − a` directly
and after subtracting any single premise. If needed, `remainder?`
searches for a combination of premises. An inequality supplies one
nonnegative difference and an equation supplies both orientations.
Each step cancels a negative coefficient by subtracting a multiple of
a premise. Only the premise can receive a variable multiplier.
At each admitted assignment the remainder is at
most the accumulated positive scale times `b − a`.
[`remainder?_sound`](../../../Silmaril/Logic/Lem/Numeric/Solver/Thms.lean)
therefore proves the original inequality on success at **any** search budget.

Without a width hint, `width?` tries the direct difference and then
uses only equations to propose a polynomial for `stop − start`.
In both cases it checks `start + width = stop` against the original
ranges. An incorrect hint or a candidate corrupted by integer division
cannot authorize a slice.

For each formal parameter, `solve?` preserves a direct observation of
that slot verbatim. For other left sides it looks for a constant plus
a positive constant times the parameter. Evaluations at zero
and a unit assignment propose the coefficients. Polynomial equality verifies
the affine shape. Division of the proposed difference gives a candidate.
Substitution and a second check cover every equation, including nonlinear
ones. [The proofs](../../../Silmaril/Logic/Lem/Numeric/Solver/Thms.lean)
trust neither the probes nor the candidate. A missing independent pivot
or inexact division can prevent a solution.

### Symbolic strides

```lem
val pick : forall 'a ''s ''w ''i ''j. ''w >= ''i + 1, ''s >= ''j + 1 =>
  vector 'a (''s * ''w) -> vector bool ''s -> vector bool ''i -> vector bool ''j -> 'a
let pick xs stride row col = let part = xs.[''s * ''i .. ''s * (''i + 1)] in part.[''j]
```

The last three arguments fix the stride and both coordinates by their
lengths. The slice contains one row of `s` elements. Direct access at
`s*i + j` gives the same value. The gap for the strict bound is
`s*(w − i − 1) + (s − j − 1)` over the integers. The first premise
can be multiplied by the nonnegative stride. The second excludes an
empty row. Similarly, given `w = i + n`, a slice from `s*i` to
`s*w` has inferred width `s*n`, even at stride zero.

The breadth-first search tries constant multipliers first. On nonlinear
goals it can retry with monomial multiples of premises up to the goal's
degree. It visits at most 64 remainders **per pass** by default and
chooses one negative coefficient at each step. Monomials can vanish.
The scale applied to the goal stays a positive integer.

At a call, `factor?` tries polynomial long division of the observed
width and of either side of a declared equation, up to 64 terms per
candidate. It checks the stride's positivity and the product against
the original width. `factor?_unique` follows by natural-number
cancellation. By `factor?_none`, even one admitted assignment with
a zero stride or a nondivisible total precludes this inference. For
example, the vectors of widths `s` and `s*n` can both be empty for
every `n`. A family returning `n` then needs another observation or
an explicit size argument.

Failure of open search means unknown. Polynomial expansion can be large.
There is no general satisfiability test or principal numeric inference claim.
A scheme with inconsistent ranges has no admitted instance.

## File linking

[Numeric.Adapter](../../../Silmaril/Logic/Lem/Numeric/Adapter/Defs.lean)
is a component of the [standard linker](lem-elaboration.md). The following
entry point runs it on named files.

```lean
module
import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Numeric.Adapter.Defs

open Silmaril.Logic.Lem

def checkVectors (sources : Elaboration.Sources) :=
  Elaboration.linkSourcesWith (Numeric.Adapter.rules .hol .unit)
    (Numeric.Vector.types .unit) (Numeric.Adapter.adapter .hol .unit).hooks sources
```

Use `Elaboration.Adapter.combine` for a shared target and type interpretation.
The component receives rule inclusion and a faithful embedding of its primitive
basis. `Numeric.Adapter.operations` exposes the same vector inclusion for
pattern views. If a datatype model `D` already interprets the two initial
heads, `Vector.types_eq` proves `Vector.types D = D` and `adapterAt` accepts
that equality. Other nominal heads are unchanged by `Vector.types_other`.

Mixed nominal names use the [shared type profiles](../../../Silmaril/Logic/Lem/Elaboration/Scope/Profiles.lean).
The `Source.TypeIn.binding` rule requires the declared argument kinds in
order. At every assignment the result must agree with `Source.bindingAt`,
which first specializes the visible definition and then substitutes type
arguments. This preserves the canonical head of a nominal and expands a
transparent alias. Sized constructors published in `World.familyAt` use
the same instance selector as functions.

Import [`Numeric.Adapter.Nominal.Thms`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/Thms.lean)
for the connection to [checked datatype groups](lem-datatypes.md).
The theorems are in `Numeric.Adapter`.

- `governed_with_numeric` preserves the datatype rule for each group
  already governed by the preceding policy. It can be used with
  `Datatype.Adapter.declaredIn` to recover the declaration from the input.
- `instantiates` derives `Source.TypeIn` from a checked allocation, its
  lexical type entry, and well-formed arguments fitting the entry's profile.
- `Imported.eval_constructor` requires a published constructor family,
  a conservative world extension, and resolution of the import path to
  that constructor. It identifies the Core type and the curried tagged
  injection at the client's exact sizes and type arguments.

The [file tests](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/Tests.lean)
specialize a symbolic constructor through a reordered type alias. A later
`open` shadows both the type and constructor. A parsed pattern unpacks
the original value, including one constructed through an explicit typed
import. Wrong modules, widths and argument kinds are rejected.

Seed the datatype environment with `Source.vectorProfile`, the same ordered
binding that the numeric rules put in `Rules.typeBindings`. Fixed widths in
ordinary signatures and annotations use the common body
checker. Its recursive calls can invoke other components. The
[step rules](../../../Silmaril/Logic/Lem/Numeric/Adapter/Expression.lean)
fix the source children, types, scope, element positions and bounds. Each
operation supplies its evaluation law in every type and local environment.

A symbolic `val` retains its lexical scope, including the meanings of
imported type names. A definition uses the value and type names in scope
at its own site. Only the selected target supplies a body. Late, conflicting or
unmatched specifications are errors. With no `val`, the
adapter generalizes free parameters in binder and result annotations and
independent lengths in bare vector concatenation parameters. It rechecks
the original definition against the proposed type with **no assumed ranges**.

A symbolic definition must supply all of the following.

- A source signature derivation or checked generalization of an unsigned definition.
- A concrete witness for the ranges, verified against every constraint.
  The search starts at zero, propagates simple bounds and equalities and
  can try affine pivots. Failure may mean the search was insufficient.
- A [scoped derivation](../../../Silmaril/Logic/Lem/Numeric/Source/Expression.lean)
  with canonical ordinary or numeric references, valid under **all**
  assignments satisfying the ranges. A successful sample cannot establish
  bounds, conversions or a callee's constraints.
- A [family](../../../Silmaril/Logic/Lem/Numeric/Link/Family.lean) of Core
  symbols at the canonical key. Its interpretation agrees with the
  symbolic body's direct semantics at every admitted size and type
  environment. The [batch proof](../../../Silmaril/Logic/Lem/Numeric/Adapter/Batch.lean)
  uses the Core data and vector inclusions from the designated runtime.

[Instance selection](../../../Silmaril/Logic/Lem/Numeric/Adapter/Match.lean)
matches argument types and the expected result through arrows, products,
lists and nominal arguments. The solver can propagate a known size through
a declared equality and isolate a missing summand or factor. For
example, given `p = m + n`, an input of width 3 and a result of width
1 determine offset 2. The returned `Match` certifies equality of the observed types and
admission of the callee for every admitted caller assignment. The extended search has
no general uniqueness or completeness theorem. Missing information and
inconsistent repeated slots are errors.

The same imported name can be used at several sizes, including via a
module or ASCII alias. Use `linkAfter` to continue a certified development.
`Numeric.Adapter.specialize` takes a public path, explicit lists of sizes
and ordinary type arguments, and the expected Core type. `Imported.denotes`
certifies the value at those exact arguments. `Imported.atKey` identifies
this value in a retained carrier model for any family at the resolved key.
This handles a parameter absent from the type, such as the index in a polymorphic
`nth`. The ordinary Core table has no distinguished default instance.

### Variable name restrictions

A file can impose spelling rules on variables of a nominal type, as
in the [two name sections of `basic_type.lem`][nameSections]. With
nontrivial rules in scope, the linker checks a plain numeric definition
against the exclusive family published by its own job. It requires
the exact single-name publication, an inhabited profile and no hidden
dictionary. Module aliases and transparent type abbreviations retain
the restricted nominal head.

[The checker](../../../Silmaril/Logic/Lem/Numeric/Adapter/Names.lean)
consumes each leading simple parameter at the corresponding arrow
domain. The remaining expression may use names, literals, size
variables, applications, conditionals, vectors, indexing and slicing.
An ascription or parenthesis cannot conceal another binder.
Unsupported patterns, inner lets, matches and qualified installations
still fail in restricted numeric families.

[`NameRestriction.family_checked`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Names/Thms.lean)
takes a job in a typed file, the original binding, a nonempty visible
restriction table and any subsequent extension. It identifies the
installed family in the extended world and proves `FamilySafe` at
every admitted length assignment and every ordinary type substitution.
`FamilySafe.lambda` yields `Allowed` for the next domain, even if
the body ignores that argument. A bare type parameter could become
any restricted head, so its spelling must satisfy every visible rule.
This last check can be stricter than a check on an open type alone.

Ordinary definitions and claims can consume these families in a
restricted scope. The [name checker](../../../Silmaril/Logic/Lem/NameRestriction/Check.lean)
follows the lowered vector constructors and projections.
`Safe.vector_iff` characterizes name safety of `Vector.build` by
safety of **every** source element at its lowering. `Safe.access_iff`
recovers the operand check even for an empty slice. Binder-free
match inputs retain all their local sites when a row ignores the input.
Length expressions have no term binders. The numeric checker still
requires a strict index bound or ordered half-open slice bounds.

The [clients](../../../Silmaril/Logic/Lem/Numeric/Adapter/Names/Tests.lean)
include a module alias and a type abbreviation of a restricted indexed
datatype. Both the binder receiving an indexed element and any unused
binder in a discarded element must obey the original rule. When
comparing with pinned Lem, pass the **consumer as an output root**.
Lem skips its [expression and pattern spelling checks][nameChecks]
for input-only modules.

[nameChecks]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L231-L255

[nameSections]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_type.lem#L11-L13

### Inferring domains from sized results

An unsigned function can omit named parameter types when its result
and available operand types determine them. In these two files the
result alone suffices.

```lem
(* nodes.lem *)
type tag ''w 'a = Tag of vector 'a ''w
and pack 'a ''w = Pack of tag ''w (list 'a)
```

```lem
(* client.lem *)
open import Nodes
let mk x : pack 'a ''n = Pack (Tag x)
```

Here `x` has type `vector (list 'a) ''n`. The two members have
different argument orders. The inner constructor is instantiated at
lists, the outer at elements.

- [`Adapter.fromResult?`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Domains.lean)
  runs after forward synthesis fails. It follows canonical family
  applications, conditionals, tuples and vector literals in the declaring
  scope. It does not look through shadowing binders. Each spine keeps
  its original operands, in order. The ordinary numeric installer
  rechecks the entire source against the proposed arrow, with empty
  inferred ranges and an admission witness. Explicit specifications
  still determine their own domains and ranges.
- [`Adapter.byPivots?`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Determination.lean)
  requires an independent pivot for every length and an observation
  of every type slot. `Match.Unique` identifies **any** Core
  substitution giving all the observations at an admitted assignment.
  `determine?` and `Determined.unique` cover a single observed result.
  [The proof](../../../Silmaril/Proofs/Logic/Lem/Numeric/Determination.lean)
  inverts the specialized nominal heads and nested arguments before
  invoking `solve?_unique`. The usual `Match` also proves agreement and
  admission. `determineBy?` additionally requires unique grouping.
  `clear_erase` makes this check on the whole arrow
  independent of the chosen size sample. Renaming variables in a
  noninjective width cannot justify inferring a missing domain.
- [`Shallow.FamilyValue.indexed` and `Numeric.Adapter.Imported.eval_indexed`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Indexed.lean)
  require the original indexed export, member name and nonzero numeric
  arity, a conservative extension, and the same canonical key.
  They identify the whole function and its explicitly typed instances
  in the original model. `Numeric.indexed_injection` gives its
  pointwise meaning as the curried tagged injection.
- For the two files above, [`Numeric.Indexed.value`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Indexed/Thms.lean)
  identifies the linked family with the composition of the two
  injections at **every** width and pointed element carrier.
  `specializes` characterizes exactly the accepted Core type at
  `[n]` and `[a]`. `imported` identifies any such import.
  `hol4` and `isabelle` identify the compiled batch in the induced
  target models. The only source target restriction is HOL4 or
  Isabelle. The HOL4 theorem takes a vocabulary and name stem.

#### Combining operand and result types

```lem
(* nodes.lem *)
type tag ''w 'a = Tag of vector 'a ''w
let keep (x : vector 'a ''k) (y : vector 'b ''n) = x
```

```lem
(* client.lem *)
open import Nodes
let mk (y : vector 'a ''i) x : tag ''j 'b = Tag (keep x y)
```

`Tag` supplies the result type of `keep`, which fixes its first
carrier and width. The second operand supplies an independent pair.
The inferred type of `x` is `vector 'b ''j`. `domainsWith` observes
ascribed operands and unqualified names with annotated parameter types.
It leaves other operands unobserved. It uses the same `observe` and
`collectAll` as ordinary call resolution, including the residual arrow
of a partial application. A result annotation can be omitted if
the operand observations suffice. This search introduces no fresh
parameters or constraints.

[`Match.Unique.value_at`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Thms.lean)
identifies the native specialization for **any** Core substitution
giving the observed types. It proves the callee ranges at that
substitution. `Match.Determines.refined_value` proves agreement with a checked match
that retains the observations and adds others. Both theorems apply to
the specialization in `Match.compile` and `Match.targets_realized`.

In [a nominal client](../../../Silmaril/Logic/Lem/Numeric/Shallow/Indexed/Operands.lean)
the missing domain is itself `tag ''j 'b`. The independent operand
still has type `vector 'a ''i`. `Numeric.Indexed.Operands.shape`
checks the order of both sets of slots. `world_eq` and `value_eq`
prove agreement with the explicitly annotated client in both Standard
targets for all pairs of sizes and pointed carriers.

#### Tuple payloads inside symbolic families

```lem
type row ''w 'a ''h = vector bool ''w * 'a * vector bool ''h
type box ''m 'a ''n = B of (row ''n 'a ''m) * bool
let mk x y z : box ''i 'a ''j = B (x,y,z) true
```

The result determines the widths of `x` and `z` in reverse order.
The carrier proposal follows the right-associated product to find
the missing parameter types. The installer checks the original
arguments, so `B (x,(y,z)) true` fails even though it would use the
same carrier. A class-constrained definition can compute a field
with `tag xs.[0]` when its scheme supplies a dictionary and proves
the vector nonempty.

- [`Source.LowersIn`](../../../Silmaril/Logic/Lem/Numeric/Source/Expression.lean)
  carries a symbolic key. Within a call, an indexed head can
  introduce original tuple tags. A tuple literal introduces exactly
  its source arity. Parentheses and partial applications retain
  keys. A conversion must preserve the specialized key as well as
  the carrier at every admitted assignment.
- [`KeyReference.at_member`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/Symbolic/Thms.lean)
  takes a grouped reference and any admitted assignment where its
  original scheme is ambiguous. It identifies the actual canonical
  symbol, obtains the same constructor scheme as the pattern reader
  and proves validity and erasure of the specialized key.
- `Source.LowersIn.tuple_arity` recovers the written arity from the
  specialized tuple key at any one admitted assignment.
  `components` and `at_application` recover the original operands
  and their values in every environment, including conversions.
- `Adapter.Reference.eval_indexed` takes a resolved, exclusive key,
  the exported sized member and a conservative extension. One pair
  of symbolic substitutions identifies the native curried injection
  on the original carriers for every admitted caller assignment.

Local types, exported numeric signatures and dictionaries still use
binary products. The checker rejects a flat tag that would escape
into one of those positions, including through a transparent type
abbreviation. A nonconstructor reference needs a uniquely grouped
original scheme. [Source cases](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/Symbolic/Tests.lean)
exercise the inferred and declared arrow, four fields, conflicting
abbreviations and a qualified vector call.

#### Forwarding a canonical family

An unsigned definition can forward an entire family without solving for
particular sizes. For example, with the [two original indexed
declarations][sizeddecls] in `nodes.lem`,

```lem
import Nodes
module Q = Nodes
let tag = Q.E
let box x = Q.F x
```

An include or module alias keeps the original canonical identity.
A definition like `box` installs a fresh family. The planner resolves
the source spelling before consulting the namespace's family markers.
[The installer](../../../Silmaril/Logic/Lem/Numeric/Adapter/Forward.lean)
checks the actual preceding family, availability, absence of an ordinary
entry and absence of a dictionary prefix. Qualified forwards still
require a specification. Both kinds of pending signature take precedence.

The source rule `ForwardForm` admits a free name or a spine forwarding
distinct bare parameters once each in written order. There must be
enough arrows. A local spelling cannot shadow the root of the path.
The new profile keeps both slot orders, all ranges and a checked
inhabitant. A slot can be absent from every operand and the result.
An inferred signature uses internal names for unnamed positions.

With a symbolic result annotation the usual inference runs first.
The forwarding fallback checks the exact residual type at the original
slot order and requires its grouping to be unique. This handles a
renamed `n + 2*k` and an ordinary parameter present only in an
operand. No inference of two numbers from their sum is involved.
Unannotated nested applications and argument permutations are outside
this rule. An explicit signature can supply their domains.

[The preservation theorems](../../../Silmaril/Logic/Lem/Numeric/Shallow/Forward.lean)
connect the source rule to the installed symbols and native values.

- `Adapter.Forward.eval_eta` compares the identity reference with
  abstraction and ordered application of the original symbol at every
  admitted size and every ordinary carrier environment.
- `Numeric.forwarded` takes an actual Standard family job, the source
  binding, absence of a signature and free size annotations, and public
  resolution of the new name. It yields two distinct keys in the final
  world, one inhabited profile and equality of their complete native
  functions. The retained old interpretation also covers nominal
  constructors. The equality rewrites symbolic pullbacks and typed
  imports via `Shallow.FamilyValue.imported`.
- `Numeric.family_markers` identifies both updated scope tables and
  proves each new marker of a linked job has an exclusive family in
  the final world.

[The differential tests](../../../Silmaril/Logic/Lem/Numeric/Shallow/Indexed/Tests.lean)
cover 50 two-file clients, including the [original declarations of E
and F][sizeddecls], with both `linkSources` and `linkAfter`. They also
exercise a second size present only in a nominal result, forwarding
through imported functions, and a positive affine pivot.

A nested pair in a result annotation can now determine a matching
nested pair inside the inferred domain. Three reference-positive
cases still fail. For a nested call the pin adds a hidden size to
the printed scheme or drops a lower bound. In the qualified vector
client it accepts an index of zero without a positive length
requirement. An empty vector disproves that obligation. Conversely, its
[numeric comparison][sizecompare] reports a mismatch at child
indices `w + j` and `w + 1` in `Pack (payload x)`. With identical
declarations it accepts `Pack x` and prints the expected field indices
in both schemes. Standard checks the nested applications at those
widths and rejects a specialization at the outer width alone. The pinned HOL printer reports
`Recursive function with nvars` on the reference-positive clients.
The Isabelle printer writes underscores for the lengths of `mk`.
The model theorems make no claim about loading those generated files
in a prover.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Tests
python3 tests/lem/numeric.py
```

### Explicit family imports

The [import laws](../../../Silmaril/Logic/Lem/Numeric/Adapter/Thms.lean)
characterize both acceptance and rejection of `Numeric.Adapter.specialize`.
In any policy including the numeric rules, `specialize_iff` gives three
necessary and sufficient conditions.

1. The public spelling resolves to a canonical key.
2. `World.familyAt` contains a family at that key.
3. Its [shared profile](../../../Silmaril/Logic/Lem/Elaboration/Scope/Profiles.lean)
   satisfies `InstanceType`. Both argument counts agree, all ranges hold,
   and erasing lengths then substituting types gives the requested Core type.

`specialize_at` takes a resolved key and installed family.
`specialize_pending` uses a linked installation job with
`Publication.pendingFamily` and a spelling of that key. The linker
guarantees discharge at the registered profile. `specialize_after` takes
an earlier typed import, a conservative extension and two spellings of the
same key. The later import succeeds with the same arguments and value.
These laws concern the explicit **Core** type. Search for missing arguments
or class dictionaries has separate obligations.

For the default linker, import
[`Numeric.Adapter.Standard.Thms`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Standard/Thms.lean).
`standard_specialize_at` and `standard_specialize_pending` characterize
`Standard.Linked.specialize` with one additional requirement. The resolved
key must have neither a qualified signature in the class adapter's numeric
table nor a qualified marker in the public namespace. This check applies
to every alias of the key.

For example, the file tests use the following abbreviation and signature.

```lem
type access ''i 'b ''n 'a = vector 'a (''i + ''n) -> 'b -> 'a
val nth [`pick`] : forall 'x ''i 'y ''n. ''n >= 1 => access ''i 'y ''n 'x
let nth v ignored = v.[''i]
```

With types `[bool, nat]` and sizes `[0, 2]` or `[1, 1]`, the Core type
is `vector bool 2 -> nat -> bool` in both cases. The same input vector
`[|false;true|]` yields different elements. The tests shadow `access`
between the signature and definition and re-export `pick` in a later file.
Swapping the type arguments or supplying sizes `[2, 0]` fails.
The pinned Lem identity backend rejects the three-line `access` example
because it cannot discharge its input-width constraint.

For a development under the numeric policy, `linked_definition` recovers
the active source and final binding from an installation job, and
`linked_spec` recovers a visible specification and matching final profile
from `Build.familySpec`. Given this metadata and a public spelling,
`specialize_source` characterizes every named assignment by the original
source ranges and the instantiated lexical type. For a union policy,
use `instanceType_source` with the corresponding
component's declaration evidence. Inclusion lets a component submit its
rules but does not attribute every installation to it.
`Defines.later` transports the original binding and its interpretation
at every admitted size through any `Elaboration.Extension`. Given that binding
and resolution of the client's public path to the same key,
`Defines.eval_import` proves agreement with the original symbolic body
at the exact arguments in the typed import.
`Realization.eval_call` identifies the value with the callee body in
the induced environments. Heterogeneous equality accounts for the
transport between Core's instantiated and substituted carriers.

## Whole-family denotation

[Scheme.Values](../../../Silmaril/Logic/Lem/Numeric/Shallow/Defs.lean)
is a dependent Lean function on natural assignments satisfying the
scheme's ranges and on arbitrary environments of pointed type carriers.
Its codomain interprets the original symbolic type. `Scheme.valuesEquiv`
is a bijection with models of the existing family fragment. Its inverse
assigns each specialized Core symbol the corresponding function value,
using `Ty.denote_erase` to transport the carrier. No finite width limit,
parametricity assumption or identification of equal erased types is involved.

`Shallow.family? development path profile` resolves a public spelling,
checking the full scheme and both arities. Use the returned
`FamilyValue.apply ν ok δ` or `atModel hd ν ok δ` on provably equal
carriers. The result keeps the canonical key and the original symbol
inclusion. A qualified lookup uses the **lowered** profile with its
dictionary prefix. [Signature.uncurry](../../../Silmaril/Logic/Lem/Numeric/Shallow/Qualified.lean)
takes that prefix as a tuple of dictionaries in source order.

| Law | What the hypotheses establish |
| --- | --- |
| [`Scheme.denote_compile`, `Adapter.Match.compile`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Thms.lean) | Given faithful data and vector inclusions, compiling the whole batch yields the direct symbolic function. For any checked match, compiling the call agrees with pulling the function back along **both** substitutions. The match supplies the proof that every caller assignment admits the callee. |
| [`Entails.subst`, `admitted_comp`, `Scheme.Values.pull_id`, `pull_comp`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Composition.lean) | If each stage preserves admission, the original arithmetic obligations hold after substitution. Pulling back a native function twice agrees with pulling back once by the composed type and size substitutions. `Ty.subst_comp` identifies the two presentations of the result type. |
| `Family.compile_comp`, `Adapter.Realization.denote_comp` | With faithful primitives, pulling back a compiled call agrees with compiling the composed call. With a realization of the first call in a later world, that world's call to the wrapper agrees with the direct call in the original world. |
| [`Numeric.published`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Standard.lean) | A standard installation job publishing a family, its original name and right side, and a public spelling resolving to its key give a checked source body and a native equation for the entire export. The two cases cover ordinary and dictionary-passing bodies. |
| `FamilyValue.imported`, `qualified`, `constructor`, `later` | Exact ordered imports agree with evaluation of the function. Qualified realizations agree after supplying arbitrary dictionaries. A published sized constructor agrees with its datatype interpretation. Conservative continuation preserves the whole function at the same key. |
| [`Scheme.hol4_compile`, `isabelle_compile`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Targets.lean) | Reading fresh HOL4 definitions or decoding the extended Isabelle table gives the same function under the same primitive hypotheses. |
| `Family.hol4_equations_iff`, `isabelle_equations_iff` | In the induced models, the comparisons of the named symbols with a compiled body hold at **all** admitted sizes iff the native functions are equal. Each comparison links both sides in a shared layout. |

[Matrix.Diagonal](../../../Silmaril/Logic/Lem/Numeric/Shallow/Diagonal.lean)
uses the original [parsed Matrix.cell](../../../Silmaril/Logic/Lem/Numeric/Shallow/Matrix.lean).
The first specialization takes the diagonal of a square matrix and
makes each element a vector of length equal to the diagonal index.
The second chooses index `n` and side `n + 1`. The solver certifies
each substitution. Transporting the original bound gives
`(n + 1) * n + n < (n + 1) * (n + 1)`. Both translated batches
return the vector at that position for every natural `n`, including
zero, and every input. These specializations are typed clients of the
parsed export. They require no new Lem syntax.

These target statements use the internal HOL4 vocabulary and Isabelle/HOL
translation. The infinite quantification is in Lean. There is no single
foreign dependent declaration. The optional external checks below use
individual widths.
Equations for a finite list of sizes do not suffice for the converse
implication on an infinite domain.

### Vector operations without imported constants

At a given width, the [Church encoding](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Defs.lean)
passes the elements in source order to a curried selector. At width two
the encoding of `[|x; y|]` is `fun f => f x y`. At width zero it is
the identity on the element type. [The Core terms](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Primitives.lean)
use variables, lambdas, application and Boolean literals. The primitive
fragment is empty. A bounded slice gathers positions `lo + i` for
`i < count`, using the same `Pattern.sliceIndex` as the positional model.

[The laws](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Thms.lean)
distinguish canonical encodings from arbitrary functions.
`decode_encode` recovers all coordinates. The converse fails even at
width zero, where a constant Boolean function differs from the identity.
`eval_literal` and `eval_cons` preserve canonical form. `gather_any`
returns canonical form even on an arbitrary functional input. Consequently,
`getGather_eq` equates indexing after a gather with indexing at the mapped
position on the **whole** function carrier.

| Interface | What it establishes |
| --- | --- |
| [`Vector.Church.hol4Model_eq`, `isabelleModel_eq`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Targets.lean) | Reading the fresh HOL4 definitions or the checked Isabelle terms, encoding vector inputs and decoding vector outputs yields exactly `Vector.model T`. The terms may be interpreted under a different nominal type model `U`. |
| [`Scheme.hol4_realized`, `isabelle_realized`, `Adapter.Match.targets_realized`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Realization.lean) | Extend a parent with these vector meanings. Given its faithful Core data inclusion, both translated families agree with positional evaluation for every admitted assignment. A checked match of a parent symbol gives agreement with pullback along both substitutions. HOL4 uses a vocabulary for each arity. |
| [`Vector.Church.hol4_primitive`, `isabelle_primitive`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Independent.lean) | For an independent HOL4 model supply standard carriers for `U` and a ground type substitution. For the Isabelle object term supply equivalences for its ground atoms in the HOL reduct. Neither requires a vector constant equation. `hol4_getGather` and `isabelle_getGather` establish the indexing equation in the target logics. The latter uses the Isabelle/HOL axiom schemas. |

[`Matrix.rowCode`](../../../Silmaril/Logic/Lem/Numeric/Shallow/MatrixCode.lean)
builds the entire row and column operation in a single closed term for
each admitted assignment. Its two position maps reuse the certified
nonlinear bounds. `hol4Code_eq` and `isabelleCode_eq` identify the
resulting functions with the actual export of the parsed file.
`hol4At_cell` and `isabelleAt_cell` give the element at each instance
in independent models. The [examples](../../../Silmaril/Logic/Lem/Numeric/Shallow/RealizationTests.lean)
specialize these implementations twice and compare with compiling the
composed diagonal call.

### Whole-term substitution

[`Vector.Church.Inline.term`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Inline.lean)
replaces references at their actual type arguments. It uses the
closed implementations above, rewrites binder types and weakens each
replacement under the surrounding binders. `vectors.closed` takes
a Core term over the vector signature to the empty signature.
`data.withVectors` additionally handles the six ordinary Core data
operations, leaving only those operations in the target signature.
Definitions imported from other libraries need their own replacements.
`Inline.onTerm` uses the existing `ToHOL.refs` list. It permits
a table defined only on the instances occurring in the input term.
`Inline.eval_onTerm` and `Inline.onTerm_free` check the corresponding
semantic and syntactic obligations locally. `Scheme.onCode_eq` lifts
this result to a family. No replacements are needed for unrelated
names or unused instantiations of a polymorphic declaration.

The [logical relation](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Relation.lean)
compares ordered coordinates recursively. The target vector must
pass related elements to its selector. A related pair of functions
takes related inputs to related outputs. The readback of an arrow
encodes its native input and decodes the result. Products and lists
use the relation on their components. Bit becomes Bool. A foreign
nominal type keeps its name, numeric slots and translated type
arguments. Readback at that type needs equality of the two carriers.
`readable T δ a` discharges this for any shared base model `T`
when `Stable a` holds. This allows sized and nested foreign heads
whose own arguments contain no vector or bit, as well as vectors
of such heads. Type parameters are arbitrary pointed carriers.

| Interface | Guarantee |
| --- | --- |
| [`Inline.Sound.eval_term`, `read_value`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Preservation.lean) | Related environments yield related values. Readback of a closed term with a readable result equals its native value. `vectors_sound` and `data_sound` prove the import laws for all their instances. `Inline.Sound.withVectors` extends any other verified parent. |
| [`Inline.Clean.term`, `vectors_clean`, `data_clean`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Elimination.lean) | Absence of vector and bit heads in the resulting context, result type, lambdas, global schemes and every type argument. This syntactic check is independent of the interpretations. |
| [`Scheme.eliminate_targets`, `eliminate_free`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Elimination.lean) | For a body over data and vector primitives with a readable interface, readback in each induced target equals the original positional function at **every** admitted size and type assignment. The compiled members have no vector slots. `Adapter.Match.inline_eq` and `Shallow.FamilyValue.inline_eq` connect arbitrary verified parent replacements to checked substitutions and canonical exports. |
| [`whole_hol4`, `whole_isabelle`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Whole.lean) | Whole closed terms over the vector signature agree in independent models under the corresponding carrier conditions for the primitives above and a readable result. No imported constant equations are required. |
| [`Inline.Sound.holds_iff`, `of_hol4`, `of_isabelle`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Satisfaction.lean) | Source truth coincides with target truth on encoded environments. Universal truth in either induced target implies source truth for readable contexts. |

The [counterexample](../../../Silmaril/Logic/Lem/Numeric/Shallow/EliminationTests.lean)
uses the assertion that, at width zero, `p xs` implies `p []` for
every predicate `p`. The source has a unique empty vector. A target
predicate can distinguish the constant true function from identity.
Thus universal quantification over **unrestricted** target inputs
does not in general preserve source truth. The same tests equate
the automatically compiled matrix function to the actual export.
[Parsed higher-order cases](../../../Silmaril/Logic/Lem/Numeric/Tests.lean)
pass a pattern segment to a function, construct a bit vector and
recheck the rewritten syntax at four sizes.

The compiler expands selectors with the width of the specialization.
The ordinary file linker continues to store nominal Core families.
Clients opt into substitution. For arbitrary imports, provide
`Inline.Sound` for semantics and `Inline.Clean` for slot elimination.
An opaque nominal whose carrier changes when its argument is
translated needs a richer representation than the current equality
at foreign heads.

### Equations and assertions on unrestricted target inputs

To preserve truth in both directions, opt into
[`Vector.Church.normalize`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Canonical/Defs.lean).
This is a typed Core function. For a vector it projects each element,
normalizes it and packs the positions in order. For an arrow it wraps
the function, normalizing its input before application and its result
afterwards. For products and lists it uses the existing Core projections,
pairing and list fold. It leaves ordinary parameters, bits and opaque
nominal values alone.

For a readable type, [`eval_normalize`](../../../Silmaril/Logic/Lem/Numeric/Vector/Church/Canonical/Thms.lean)
proves that the function computes `put (read y)` on **any** target
value `y`. Reading undoes putting, so the function is idempotent and
fixes every encoded input. It can change the behavior of a function
on noncanonical arguments.

- `Inline.canonical` applies the substituted assertion to normalized
  inputs. `Inline.canonical_hol4_iff` and `canonical_isabelle_iff`
  equate unrestricted truth in the induced prover models with source
  truth. They require readable context types, faithful data and list
  operations and a related replacement for each referenced instance.
  The width-zero counterexample above becomes true with this translation.
- [`Scheme.canonicalCode`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Canonical.lean)
  normalizes a compiled member at its entire type. `nativeCode_canonical`
  proves that native readback is unchanged. `canonical_hol4_iff` and
  `canonical_isabelle_iff` characterize equality of the two readbacks
  by target equations for **all** admitted assignments, even at
  higher-order types. Use `onCode_eq` to identify either side with
  a symbolic body when the parent supplies its imported instances.
- `Scheme.eliminateCanonical` combines substitution and normalization
  for an initial numeric body. `eliminateCanonical_free` excludes bit
  and vector heads. `eliminateCanonical_hol4_iff` and
  `eliminateCanonical_isabelle_iff` compare two such bodies directly
  by their positional denotations. A readable interface and the
  ordinary data and list inclusions suffice. `Elaboration.World.initial`
  supplies both inclusions. Normalization introduces no additional
  global declarations.

The [kernel tests](../../../Silmaril/Logic/Lem/Numeric/Shallow/EliminationTests.lean)
connect the normalized function with the parsed matrix export. They
compare passing a vector and passing its full slice to an arbitrary
predicate, at every width. They also test a list of pairs containing
nested vectors on a noncanonical input. Building a selector for each
position can require quadratic syntax in the width. The type parameters
remain abstract at each member, and the carrier obligation for opaque
nominals still applies.

### Replaying vector equations in HOL4 and Isabelle

Run the [optional replay](../../../tests/lem/numeric_vectors/replay.py)
from the repository root with [HOL4 at b92a6db5](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f)
and [Isabelle2026](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026_linux.tar.gz)
(`096842708b28`). The HOL4 standard kernel sequence suffices.
With Poly/ML 5.9.2 installed, run `poly --script tools/smart-configure.sml`
and `bin/build --stdknl --seq=tools/sequences/kernel --no-helpdocs`
in that checkout. Put `isabelle` on `PATH`.

```sh
HOL=/path/to/HOL python3 -B tests/lem/numeric_vectors/replay.py
```

For each [sample term](../../../tests/lem/numeric_vectors/Check.lean)
the Lean kernel checks that the two translations agree on every lambda,
application, variable position and binder type. The first ground atom
represents the element parameter. The test printer accepts just this
fragment and prints the atom as a schematic type variable.

Each prover checks 18 equations with no hypotheses or oracles. Four
matrix instances compare the row and flat functions and select the
specified element of a canonical input. Four slices cover zero width,
the right endpoint, the full vector and a proper interior. Two checks
prepend to an empty and a nonempty vector. Two more pass empty
and interior slices to a higher-order argument after whole-term
substitution. The last two check normalized consumers on unrestricted
inputs at widths zero and two. The kernel identifies the generated
consumer with its pure lambda implementation at arbitrary width.
Both provers must reject bypassing normalization at width zero and
changing the expected matrix coordinate from 4 to 3.
These finite runs check the selector implementation. They leave the
test printer and the upstream Lem printers outside the Lean proof.

## Class constraints on symbolic families

```lem
open import Basic_classes
val firstEq : forall 'a ''n. Eq 'a; ''n >= 1 => vector 'a ''n -> 'a -> bool
let firstEq xs x = xs.[0] = x
```

Import [`Numeric.Adapter.Constrained.Thms`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Thms.lean)
to use both kinds of constraint. The following entry point includes
the numeric and [class](lem-classes.md) adapters.

```lean
module
import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms

open Silmaril.Logic.Lem

def checkQualifiedVectors (t : Surface.Target) (ss : Elaboration.Sources) :=
  Elaboration.linkSourcesWith _ (Numeric.Vector.types .unit)
    (Numeric.Adapter.Constrained.adapter t .unit).hooks ss
```

For a larger policy, [`Constrained.extend`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Defs.lean)
takes the existing adapter, its numeric and class components and the equality
`D = Vector.types T`. It adds the mixed declaration and expression rules.
If all three components are already in the policy, prepend `Constrained.hooks`
to ordinary dispatch. The class and mixed components project their own
typed notes. The numeric component supplies the vector primitives. Keep
these projections when calling `linkAfter`. The
[integration test](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Integration.lean)
runs [`Standard.linkSources`](lem-standard.md) on the prepared datatype carriers.
`Standard.Linked.specialize` rejects keys with hidden dictionaries, including
their aliases. Use `Linked.specializeQualified` to request their plain source
type and `Linked.qualifiedNumeric` to recover their binding rule.

The lexical `val` fixes the class identities, parameter order, ranges and
symbolic type. The public family takes dictionaries in the written order.
Application infers the instance from the plain type, then uses the class
adapter's visible factories in order. An explicit
[`Constrained.specialize`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Import.lean)
accepts the class and mixed components, the development, path, sizes, types
and expected *plain* type. Its `Imported` result contains the canonical
callee, the exact lists as assignments, the checked term and an `Applies`
derivation. It handles size parameters absent from the type.

| Law in `Constrained` | Hypotheses and conclusion |
| --- | --- |
| `Signature.specializes` | Given signature formation, specialization returns exactly the class adapter's lowered scheme iff the named ranges hold. |
| `linked_spec`, `linked_definition` | In the three-component policy, a class-qualified family specification survives at its exact profile. For a family installation with the corresponding lexical signature and binding, recover the source and a realization in the final world. |
| `binding_of_classes`, `Defines.later` | In a larger policy, first attribute the binding to one of the two numeric rules. A nonempty class prefix selects the mixed rule. A conservative extension preserves its realization. |
| `Body.eval` | For that realization, every admitted size, type environment and ordered dictionary tuple gives the direct symbolic value of the body after uncurrying the installed symbol. |
| `AtUse.denotes`, `Applies.denotes` | At a checked symbolic occurrence or ordinary call, the independent class semantics specifies exactly the evaluated value. This uses the adapted world's data law, the visible factory table and the lexical dictionaries. |

### Classes indexed by a length

The class parameter itself can be a length. Use
[`Numeric.Class.standard p`](../../../Silmaril/Logic/Lem/Numeric/Class/Standard.lean)
with a prepared Standard plan `p`, or compose `Class.adapter t D`
before the ordinary class and numeric adapters. Pass the resulting
`.hooks` to `Elaboration.linkFilesWith` or `linkSourcesWith`.
`Class.part p` and `Class.base p` identify the two components.
This supplement leaves the default Standard reader and the
ordinary type-parameter class rules unchanged.

```lem
class (C ''n) val run : vector bool ''n -> bool end
instance (C 2) let run v = v.[1] end
let test = (run : vector bool 2 -> bool)
```

* [`ClassIn`](../../../Silmaril/Logic/Lem/Numeric/Class/Defs.lean)
  checks each method in the declaring namespace with one size slot
  and no ordinary parameters. The full method order determines the
  dictionary. Active selectors are families with one hidden input.
  The class reserves a name without introducing a nominal type.
* [`Header.selector_correct`](../../../Silmaril/Logic/Lem/Numeric/Class/Selector.lean)
  identifies the Core projection with the dictionary component at
  every width, including zero, for every input dictionary.
  [`Selectors.realized`](../../../Silmaril/Logic/Lem/Numeric/Class/Thms.lean)
  transports this entire table to the final class world.
* [`InstanceIn`](../../../Silmaril/Logic/Lem/Numeric/Class/Instance.lean)
  requires a literal width, a visible numeric class and exactly one
  body per method. The [linker](../../../Silmaril/Logic/Lem/Numeric/Class/Adapter.lean)
  checks every normalized body in the preceding world at its
  specialized type, even for hidden methods. One ordinary definition
  packs the dictionary. `Instance.imported` preserves each component
  through any later extension. `Instance.source` identifies it with
  a reading of the **same** body given realized child forms.
* [`Call`](../../../Silmaril/Logic/Lem/Numeric/Class/Call.lean)
  checks the resolved selector, its profile and the newest factory
  at the canonical class key and inferred width. The original
  operands or expected result guide inference. The selector is
  inlined as for ordinary classes. `Call.eval` needs the data
  interpretation for projections.
  [`Meaning.proposer`](../../../Silmaril/Logic/Lem/Numeric/Class/Meaning.lean)
  composes with other expression readers. It reselects the factory
  and compares the entire term. Use the preceding world if there
  has been an override. [`Meaning.denotes`](../../../Silmaril/Logic/Lem/Numeric/Class/Read.lean)
  relates a saved definition to its direct source meaning.

The [kernel tests](../../../Silmaril/Logic/Lem/Numeric/Class/Tests.lean)
read the above client on both Standard selections. With explicit
vector carriers they also prove the result is the second element
for every input, including both induced target readings. Executable
tests cover multiple methods, reordered bodies, aliases, imports,
overrides, shadowing, width zero and rejection cases.

The [pinned checker][numericinstance] rejects variable or default
numeric instances. Its generated module name ends in `const`,
so two literal instances of one class need distinct modules.
The header passes `-ident`, `-isa` and `-hol`. The width-two,
multi-module and signed explicit-bit clients pass `-ident` and `-isa`.
Their HOL runs exceeded a 12-second limit. The original
[`classes.lem`][numericclassfixture] fails at `0b0000` with an
unsatisfied vector numeral constraint. The separate signed client
uses four explicit bit elements. Pinned Lem accepts the zero-width
instance alone but reports free variables on the empty-vector
assertion. It accepts an index equal to the width, which the
embedding rejects to keep element selection in bounds.
These comparisons do not establish foreign printer correctness.

### Signatures constrained by a length class

```lem
class (C ''n) val run : vector bool ''n -> bool end
let alias xs = run xs
val f : forall ''w. C ''w => vector bool ''w -> bool
let f xs = alias xs
instance (C 2) let run v = v.[1] end
let test = (f : vector bool 2 -> bool)
```

Neither definition requires a preceding concrete instance. The
[composed family test](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Tests.lean)
proves in the kernel that for **every** natural width, vector and
supplied method, the linked `f` applies that method to the vector.
It also reads the width-two client in both Standard selections and
proves the second-element equation for both induced target readings
with explicit carriers.

* [`Class.Qualified.hooks`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Install.lean)
  takes the class and numeric components, alignment of the vector
  carriers, an optional numeral reader and an optional ordinary class
  inventory. `Class.standard` supplies both. Put `Class.hooks`
  first for direct calls to concrete methods.
* [`Specifies`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Signature.lean)
  records the type parameters, numeric ranges and ordered class
  predicates. Each predicate binds a canonical class to a type or
  size slot. The lowered scheme adds one dictionary arrow per
  predicate. `admits_iff` recovers all written ranges.
  [`Origin`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Body.lean)
  checks the frozen signature or a free canonical forward with
  distinct unannotated operands in order. Both routes check the
  entire RHS. A definition needs a witness of its size constraints.
* [`Use`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Use.lean)
  retains the full installed profile and a substitution satisfying the
  callee ranges throughout the caller domain. [`prepare`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Symbolic.lean)
  checks the lexical slot, class, width equality and layout throughout
  that domain. A concrete factory requires a provably constant width.
  Plain numeric resolution refuses a marked qualified family, so a
  written tuple cannot impersonate its implicit dictionary.
* [`reads`, `source`, `installed` and `targets`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Thms.lean)
  reuse the common symbolic reader. Their [source forms](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Meaning.lean)
  interpret only the reference, using the preceding family and
  dictionary values. Written applications, vectors and binders keep
  their own trees. `source` needs the vector carrier equality.
  `installed` uses the realization supplied by the binding rule.
  `targets` needs the data and vector model inclusions supplied at
  installation. Equality holds for arbitrary dictionary values.

The pinned `-ident` and `-isa` accept the example, the two-class
composition and both `parse_vec` clients with four explicit bits.
The bit version uses a single unterminated line because a newline
makes `#0` start a line directive in both lexers. The HOL printer
reports an [unimplemented transformation for numeric variables](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L555-L560).
Pinned Lem accepts a contradictory range and unguarded first-element
access in definitions that the embedding rejects. The embedding
also rejects wrong-class, phantom-width, duplicate, unbound and
missing instance controls, as does pinned Lem.

The checker still needs enough observations to determine the sizes.
It declines ambiguous tuple groupings and general implicit constraint
inference.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Class.Tests +Silmaril.Logic.Lem.Numeric.Class.Qualified.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Class.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Class.Qualified.Tests
```

[numericinstance]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3310-L3371
[numericclassfixture]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/classes.lem#L61-L72

### Mixed type and length predicates

```lem
class (D 'a) val pick : 'a -> bool end
class (C ''n) val run : vector bool ''n -> bool end
val test : forall 'a ''n. D 'a, C ''n => 'a -> vector bool ''n -> bool
let {isabelle} test x v = if pick x then run v else false
```

Use `(Numeric.Class.standard p).hooks`. This definition needs no
concrete instances. Its first argument supplies `pick` at the type of
`x`. Its second supplies `run` at the length of `v`, including zero.
To read the ordinary class declarations and instances in the same
link, union `Class.Whole.bundle p` with
`.ofInstall (Classes.Reconstruction.Declarations.installReaderWith p
(Class.base p) 128 (Class.standard p).hooks)`. Pass the joint
`.install` to `Class.Whole.Expressions.reader p`.

* [`Qualified.Constraints.ordered`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Thms.lean)
  compares the written predicates, interpreted by name, with the
  specialized dictionary prefix. At each position the canonical key,
  type or width, and complete dictionary type agree. The named
  assignments must agree with the type and size substitutions at
  the declared binders. The substitutions can rename and permute
  parameters. `ordinary_binding` locates the type dictionary in
  the original prefix beneath all user binders. The length rule
  additionally proves width equality for every admitted assignment.
* [`Dictionary.value_iff`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Default.lean)
  characterizes each type dictionary by the unique selected evidence
  tree in the visible factory table with all required leaves bound.
  [`Use.correct`](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Arguments.lean)
  interprets these trees and the length arguments in the callee's
  order. [`Methods.of_inserted`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Preservation.lean)
  supplies the existing ordinary method semantics inside a symbolic body.
  With no lexical dictionary binders, `arguments_installed` proves
  lookup and layout at each length input and absence of abstract
  leaves in the selected evidence for each type input. The
  [sized claim rule](../../../Silmaril/Logic/Lem/Shallow/Sized/Conditional/Thms.lean)
  uses this law. Its checker still supplies only the length inventory.
* [`source_varying` and `equations_varying_iff`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Varying/Classes.lean)
  use one reading of the original operand across incoming models.
  Ordinary method projection needs the Core data law. `Projects.of_lengths`
  discharges this premise for length-only predicates. The target equation
  also requires the stated reduct, data and vector interpretations and
  agreement on numeral payloads. These are equations in the induced models.

The [mixed tests](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/MixedTests.lean)
prove that the selected Standard installation has a Whole reading.
With explicit vector carriers the kernel proves the displayed equation
for every width, pointed type, dictionary pair and input. A second proof
uses the guarded first element at every positive width.
`reordered_eq` proves the importing client's equation with two
type and two size binders in reverse order and four independent
dictionary arguments. It also holds when the two widths coincide.
Executable checks read every job in clients with module aliases,
inferred forwards and equal dictionary layouts at distinct class
keys. Duplicate constraints, missing instances and invalid ranges fail.

Pinned Lem emits the displayed definition for Isabelle and omits the
body for HOL4. The common linker reports the unfulfilled numeric signature
on HOL4. With the target guard removed, both embedded selections read
the body. The pinned HOL printer then encounters the numeric-variable
limitation above. The pinned identity and Isabelle backends accept the
clients, including the reordered predicates. They also accept `xs.[1]`
under `''n >= 1` because [the pin checks a nonnegative difference](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1508-L1514).
The embedding rejects this access since width one is admitted.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Class.Whole.MixedTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Class.Whole.MixedTests
```

### Reading a complete link with length classes

Import [`Numeric.Class.Whole.Read`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Read.lean).
For a development `b` built with `(Numeric.Class.standard p).hooks`, use
`(Numeric.Class.Whole.reader p).files? b.files rfl rfl`. The common
`ReaderAt.covers` turns success into a matching source tree for the
entire link. For other declaration kinds, union `Class.Whole.bundle p`
with their installation bundles at `some (Class.policy p)` and `p.types`.
Pass the joint `.install` to `Class.Whole.Expressions.reader p`.

* [`Class.Whole.linked`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Thms.lean)
  takes an installation job in the link marked by `site`. It recovers
  the actual prefix, matching installation and suffix. It handles length
  class headers, pending numeric signatures and family definitions from
  either component. Their declarations imply coverage without a separate
  expression search. A header installs the active dictionary projections
  at every width. The profile for a definition starts at the **written**
  RHS underneath its formals and implicit dictionaries. Its
  [equation](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Defs.lean)
  interprets this tree, closes the formals, then curries the dictionaries.
* [`contract_domain`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Models.lean)
  identifies the operand indices with **all** assignments satisfying the
  pending scheme. A promise may describe an empty domain. `impossible`
  rules out covering its definition. At fixed vector carriers, for any
  preceding term model and chosen length-qualified trees,
  `unique_assignment` and `computes_iff` characterize the single
  primitive table satisfying the source equation. This does not force
  arbitrary primitive installation policies to admit that table.
* [`Factory.table?`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Factory.lean)
  checks a literal instance separately. It unpacks the saved definition,
  checks the new entry in the ordered factory history, and reads each
  field against the corresponding source method in the preceding world.
  `Factory.original` retains both the written body and its normalized
  binding. `Table.once` gives one source position per slot, including
  selectors omitted on the target. `Table.agrees` proves the designated
  runtime equation. The factory adds a definition and metadata, so
  `Table.bijective` gives unique model expansion. `Table.equation`
  also holds after any suffix in each model admitted by the extension
  policy. `Table.denotes` interprets its fields when the incoming reduct
  supplies the data and list models and realizes the combined expression
  language on the prepared carriers.
* [`Expressions.proposer`](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Expressions.lean)
  combines numeric references with Standard forms, including in instance
  bodies. `licensed` and `realizes` use the policy and incoming runtime.
  For a selected claim, `targets` equates its direct truth with entailment
  in each induced target of the same development. Declined readings and
  exhausted fuel give no certificate.

[`Source.Meaning.Replay`](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Replay.lean)
uses `Basis.includeAt` to keep vector symbols reducible across an
extensional equality of type models. Both `hooks` and `proposer` come
with equality to the original dispatchers, including failures.
`Class.Whole.Expressions.replay p` gives this presentation for the
supplement. No change to the Standard policy or primitive model is required.

The [two-file test](../../../Silmaril/Logic/Lem/Numeric/Class/Whole/Tests.lean)
proves coverage of all 12 jobs under both selections. A method calls a
previous instance through a module alias. Three equally typed fields
occupy slots `[1, 0, 2]` in source order. The kernel rejects exchanged
bodies against the fixed factory. Linking the exchanged source afresh
reverses the two executable claim observations from `[true, false]` to
`[false, true]`.

The pinned identity and Isabelle backends accept both versions.
The HOL printer stops at the numeric-variable transformation above.
[Method lookup](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1797-L1817)
also rejects the unopened and shadowed method names. A published
numeric selector must resolve to the original key, class and slot.
For an omitted selector, the supplement requires an unqualified
class reservation and no colliding value. Both selections check all
three bodies and reject an index equal to the width in the HOL-only
method. Pinned Lem accepts this out-of-bounds variant. Without the
ascription on the argument of `P.helper`, the pinned checker reports
inconsistent constraints where this linker uses the known instance width.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Class.Whole.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Class.Whole.Tests
```

### Tuple grouping in numeric calls

A flat triple and a pair ending in a pair can have the same Core
carrier. Their source arities can select different instances. For
example, given a family with plain type `vector 'a ''w -> 'a -> bool`,
`f [|flat|] nested` must fail even when there is no class constraint.
The same element grouping is required at all positions of a nonempty
literal, even in an unused local binding.

- [`Operations.vector_agreement`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Thms.lean)
  recovers a valid common element key at every position of a successfully
  checked nonempty vector whose carrier has ambiguous grouping.
  [`readGroup`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Grouping.lean)
  uses the common reader for vectors, strictly bounded indexing and
  half-open slicing. Both access forms preserve the element key.
- [`Calls.hookKeys_sound`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Call.lean)
  and [`Constrained.expressionKeys_sound`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Call.lean)
  yield an [`Application`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Spine.lean)
  for the exact syntax, term and local keys on success. The identifier
  rule alone cannot recover the surrounding application. This certificate
  relates the original operands in order to the selected reference and to
  the premises justified by the common checker.
- `InstanceKeys.inst.fits` and `determined` constrain every occurrence
  of each parameter to the same key. In dictionary selection,
  `InstanceKeys.clear` proves the scheme at the chosen size itself
  has unique grouping before ordinary type substitution.
- [`Application.denotes`, `PlainHead.denotes` and `Constrained.Selection.native`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Application.lean)
  characterize the value in every environment. For a fixed selection
  the original factory trees determine the dictionary values.
  `Constrained.Signature.invoke_denote` identifies application of those
  dictionaries to the native family with invocation of the admitted
  Core symbol at the substituted types. The choice of factory remains
  local to the call.

The key judgments are relative to the supplied lexical keys. Search
can reject a valid call with an unknown grouping. An empty vector
supplies no element key. The unkeyed qualified import rejects ambiguous
class goals. A plain typed import specifies Core types and has no
dictionary choice.
[Source regressions](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/KeyTests.lean)
exercise both target selections with separate provider and caller files.

### Indexed constructor operands

The datatype adapter checks indexed constructors when it knows the
result type. A numeric application can infer the result from operand
types even if a field has ambiguous tuple grouping.

```lem
type row ''w 'a ''h = vector bool ''w * 'a * vector bool ''h
type box ''m 'a ''n = B of (row ''n 'a ''m)
let a = [|true;false|]
let b = [|true|]
let q = B (a,true,b)
```

The inferred type is `box 1 bool 2`. Each index has a witness in a
different vector. Replacing the triple by `(a,(true,b))` conflicts
with the declaration. If no field determines a width, a result
annotation can supply it.

```lem
type t ''n = Item of (bool * bool * bool)
val q : t 1
let q = Item (true,false,false)
```

The nested pair `Item (true,(false,false))` has the same Core carrier
and conflicts with this declaration. The [numeric operand
checker](../../../Silmaril/Logic/Lem/Numeric/Adapter/Grouping.lean)
uses the [datatype reader](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Indexed/Defs.lean)
to identify an indexed constructor and the nominal result of any
remaining arrows. The [pattern resolver](lem-patterns.md#length-indexed-parents)
checks the installed symbolic profile. The caller compares the
**whole specialized scheme** before fitting the written operand keys.

Three [instance laws](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/Thms.lean)
connect this check to the original declaration.

- `InstanceKeys.canonical` takes an ambiguous scheme and a resolved
  expression name. The constructor and expression resolve to the same
  canonical key, with empty ordinary lookup and the constructor scheme
  used by the call.
- `InstanceKeys.indexed_arrow` recovers the common first-class
  `Shape.Grouping` at the entire inferred arrow. The name must be
  unshadowed and the grouped residual must end at a nominal head
  outside the reserved tuple namespace. No expected result guide
  or hypothesis about a second checker run is needed.
- `InstanceKeys.indexed_domains` takes a declared constructor arrow,
  its installed scheme at the nominal result and a checked call with
  that grouped residual type. For a parent outside the reserved tuple
  namespace, the supplied and remaining domains together equal the
  declared payload list after size evaluation and type substitution.
  This holds for arbitrary widths and grouped ordinary arguments.
  `Imported.eval_constructor` gives the tagged injection in any
  extension that retains the datatype model.

The [source tests](../../../Silmaril/Logic/Lem/Numeric/Adapter/Nominal/GroupedTests.lean)
cover module aliases, includes, partial application and an abbreviation
that reorders two sizes and adds one. The differential suite uses
Lem's input-only mode for these clients because HOL4 output generation
can stall on a fixed-size constructor. Among 20 clients, both
implementations agree on 18. Changing the example above to `t 0`
works in Standard. Pinned Lem rejects it with a residual constraint
`(''a * -1) = 0`, even if the payload is just `bool`. Its
[normalizer](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1175-L1182)
removes a zero addend, and
[`solve_solo`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1688-L1711)
retains a lone variable times a coefficient. Standard reads zero
directly from the nominal result and checks the instance there.

A module alias or include preserves the constructor key. A fresh
definition such as `let mk = Item` retains the family, and its typed
Core import at any width has the original denotation. A source call
to `mk` still lacks the grouping of the triple. A function name
cannot acquire a constructor tag just to recover that grouping.
General symbolic tuple bodies also need their own source keys.

### Expected result keys

The [common expression reader](../../../Silmaril/Logic/Lem/Elaboration/Shape/Expression.lean)
uses the same vector and application rules under signed results, local
binders and annotations. An empty literal can take its element key from
a valid expected key at width zero. Even an empty **slice** retains
the source element key. For example, if `flat` has triple type,
`val xs : vector (bool * bool * bool) 1 let xs = [|flat|]` succeeds.
A signature with `bool * (bool * bool)` in the element slot conflicts.

[Elaboration.synthGroup_expected](../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean)
recovers validity, exact lowering and a source grouping derivation
at the requested key. It applies to any hook and any form which must
justify its own key. These include applications, vector literals,
accesses and ascriptions. The ordinary rules for forwarding a grouped
expectation through binders are unchanged.

The [family reader](../../../Silmaril/Logic/Lem/Elaboration/Shape/Family.lean)
requires a free, canonically resolved family and an empty ordinary
slot. `Rules.familyInputs` projects an optional visible profile and
ordered hidden prefix from each typed note. Union preserves each
component's projection. An absent note leaves the entire profile
visible. Duplicate notes or a reconstructed profile differing from
the installed one prevent recovery. `Constrained.Signature.inputs_lower`
proves that the actual dictionary prefix reconstructs the full
qualified profile. A custom policy composing the components must
preserve the projection to expose qualified results.

The check reuses the numeric solver and grouped specializer, passing
only the result **carrier** to the solver. It requires the operand
keys to determine the grouped result independently of the requested
key. [VisibleFamily.inputs_unique and FamilyFit.result_unique](../../../Silmaril/Logic/Lem/Numeric/Adapter/Result.lean)
fix the visible profile, and the result at a given assignment and
operand keys. Recovery can fail for missing operand types, ambiguous
signatures or a grouping determined only by an expected result.
The [two-file regressions](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/ResultTests.lean)
observe different returned coordinates after dictionary selection
and check conflicts, bounds and malformed notes on both targets.
For a call such as `tag kept.[0]`, if operand inference leaves only
an unconstrained variable, `Classes.Adapter.proposeArgs` consults
`Elaboration.Shape.headType`. The carrier proposes an instantiation.
The original operand still has to check at that type and witness the
source grouping used to choose a dictionary.

### Dictionaries in symbolic bodies

Dictionary search inside a symbolic body can use a sample assignment only
after proving that the wanted type agrees at **every** admitted assignment.
For a varying sized nominal head, [`default_priority`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Default.lean)
proves that no ordinary flat instance can match. The checker accepts the
first default for that class if it has no prerequisites. It rejects a
default with prerequisites and varying sizes nested under other heads.
An overload in a symbolic body currently needs an explicit numeric
signature. Class parameters must be types. Dictionary insertion alone
does not prove algebraic laws for a user-defined instance.

## Total vector patterns

```lem
open import Basic_classes
val edges : forall 'a ''n. Eq 'a; ''n >= 0 => vector 'a (''n + 2) -> bool
let edges [| [| x |] mid [| y |] |] = x = y
```

Element patterns use semicolons. Juxtaposition matches consecutive
segments. Here `mid` has width `n`, which may be zero. In a symbolic
lambda, local binding, single-row match or `function`, the
[reader](../../../Silmaril/Logic/Lem/Numeric/Source/Pattern/Check.lean)
accepts variables, wildcards, aliases, annotations and nested total
vector patterns. The common lexical reader checks for duplicate names
across parameters. Dictionary lookup continues to count from the
outside of the scope. A pattern can shadow a method name.

- [`Source.Captures` and `Fills`](../../../Silmaril/Logic/Lem/Numeric/Source/Pattern/Defs.lean)
  describe the original pattern. Element offsets advance by one.
  Segments advance by their width. The final offset must equal the
  input width on every admitted assignment. With a given domain,
  at most one segment at a level can have an unknown width. The
  reader subtracts the known prefix and suffix using `Solver.width?`
  and checks all bounds.
- [`Source.Capture.lower_lambda`](../../../Silmaril/Logic/Lem/Numeric/Source/Pattern/Thms.lean)
  identifies the compiled function at any input with evaluation of
  its body on the positional extension of the original environment.
  It requires faithful data and vector inclusions. With the ordinary
  pattern observations, `exists_agree`, `matches_extend` and
  `agrees_of_matches` witness a match of the specialized
  `Pattern.Pat` and identify the names, types and values it binds.
- For a bare, fixed-width vector parameter, `Adapter.proposePattern`
  tries a rigid polymorphic element type. Only a proposed scheme
  passes to the ordinary linker. That linker checks the original
  pattern and body. Symbolic pattern inference can use an annotation
  on the whole input.
- In an unsigned concatenation parameter,
  [`Adapter.freeParams`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Annotation.lean)
  can introduce an element parameter and independent lengths for
  variable and wildcard segments. Fixed vector segments contribute
  their element counts. Source offsets distinguish the fresh slots,
  which have no spellings available to the source body.
  `Source.totalWidth_eval` identifies the proposed width with the
  sum of segment lengths. The hints apply to that parameter only.
  `Source.readCaptureWith` still proves `Fills` for the original
  pattern. A signed binding cannot invent extra length parameters.

### Pinned input coverage

The [standard regressions](../../../Silmaril/Logic/Lem/Numeric/Source/Pattern/Tests.lean)
include all eight vector bindings from [basic_type][fixture], the
unsigned projections 26 and 27 from [basic_pats][pats] and the record
and three mixed abbreviations from [basic_typedefs][typedefs]. A client
imports the last record of `t32 2` and evaluates the final coordinate
of a 64 × 32 × 34 cube with ordinal labels. The replay compares all
14 bindings to the original lines.

In `test18`, `a + 2*b` and `b + (a + b)` enumerate variables in
opposite orders. After the ordinary pivots fail,
[`Adapter.Candidate.rename?`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Match.lean)
can propose a permutation from distinct, nonzero unit evaluations
relative to the zero input. The selector still proves the complete
polynomial and type equalities, including mixed products invisible to
unit probes, and all ranges. This check gives a valid specialization.
It does not assert uniqueness among arbitrary arithmetic substitutions.

The pinned identity backend accepts the definition of `edges` and
reports free type variables at its first assertion. The executable
equality client observes both outcomes. With the complete, unmodified
`Bool` and `Basic_classes` files, the mathematical linker retains the
family and 33 closed claims on each target. This check never runs
the mathematical comparisons.

### Independent lengths and overloaded numerals

[The next original binding][pats] needs no inserted specification.

```lem
open import Pervasives_extra
let test28 [| x y |] = (1:nat)
```

Pinned Lem with `-ident -print_env` infers
`forall ''a ''b 'a. (vector 'a (''b + ''a)) -> nat`.
The size list is **[right, left]**. Variants returning `x` and `y`
expose the order. With a known input width and a known width for
the returned segment, the ordinary call selector recovers both
arguments. For `test28` the total alone leaves the split ambiguous.

[The kernel-checked example](../../../Silmaril/Logic/Lem/Numeric/Shallow/Test28/Defs.lean)
imports the inline [Num.Numeral class][numeral], the
[nat conversion, its two target representations and the instance][natnumeral].
It keeps the Pervasives_extra → Pervasives → Num import path.
The [replay](../../../tests/lem/numeric.py) checks these extracts
against the pin and runs the reference on the original file through
line 45 with the full upstream library. The kernel proof uses
only the needed declarations and re-exports. A second Standard
check reads the original import and vector patterns `test26`–`test28`
from the pin. It links them after the complete `Bool`, `Basic_classes`
and `Num` files with the same two reduced re-exports. It checks the
exact profile and both accepted and rejected specializations on both
targets. The 398 closed claims in the mathematical link are retained
without evaluation.

- [`Test28.specializes`](../../../Silmaril/Logic/Lem/Numeric/Shallow/Test28/Thms.lean)
  characterizes explicit imports at any pair `[r, l]` and element
  type `a`. The requested type must be `vector a (l+r) -> nat`.
- `Test28.value` and `imported` prove the exported function returns
  1 on every such input, including both empty segments. The proof
  identifies the installed batch, the checked conversion and the
  scalar declaration at its canonical key.
- `Test28.hol4` and `isabelle` prove the corresponding equations
  in the induced target models. The pinned HOL printer reports
  “Recursive function with nvars”. The Isabelle printer leaves the
  concatenation in the output. Both warn that pattern compilation
  failed. These proofs do not certify the foreign printer output.

The standard linker supplies the same scalar component to the
ordinary and symbolic class numeral hooks. For other policies pass
a [`Constrained.Payload`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Defs.lean)
to `Constrained.hooks`. Without it, symbolic numerals are rejected.
The hook checks the original token at a determined carrier in the
preceding world. `Numerals.lift` proves that carrier agrees with
the symbolic type on **every** admitted assignment before the
class search. It retains the common lowering and the
`Classes.Adapter.Converted` evidence.
[`Lifted.denotes` and `Numeral.denotes`](../../../Silmaril/Logic/Lem/Numeric/Adapter/Thms.lean)
identify the interpretation under arbitrary user binders with the
selected dictionary's conversion of the payload. A missing instance,
an abstract numeral target or a varying carrier is rejected.

```sh
lake build --wfail +Silmaril.Logic.Lem.Numeric.Shallow.Test28.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.Test28.Thms
python3 -B tests/lem/numeric.py
```

Both `test29` and `test31` fail in the reference because [the active lexer][lexbits]
makes a binary token a numeral and there is no vector numeral
instance. The [expression fixtures 67–82][exprfixture] are inside a
comment. In particular the weak bound in 81 admits an index equal to
the width. A wildcard binder is supported, but that index remains
invalid. Refutable and multi-row patterns in size-polymorphic bodies
still need a coverage argument.

## Standalone checking

1. After layout and target selection, use [Source.signature](../../../Silmaril/Logic/Lem/Numeric/Source/Defs.lean)
   on the parsed specification. It partitions parameters in source order within
   each kind and returns a `Specifies` proof. The initial namespace recognizes
   `vector element length`, `bit`, ordinary built-ins, lists, pairs and arrows.
   Ranges use `=` and `>=`. Class constraints require separate elaboration.
2. Supply [Source.Globals](../../../Silmaril/Logic/Lem/Numeric/Source/Expression.lean)
   for the visible, resolved instances. `Global.ofEntry` lifts an ordinary
   linker entry. For a numeric declaration, choose type arguments and supply
   a numeric substitution, optionally from `solve?`. `Scheme.use?` checks
   every substituted range. `use?_spec` identifies the resulting Core symbol
   and its type arguments at every admitted size.
3. Use `Elaboration.bindingRhs` and [Source.check](../../../Silmaril/Logic/Lem/Numeric/Source/Check.lean).
   The result includes a derivation of `Source.Lowers`. The scoped fragment
   supports variable binders, application, annotations, grouping, local
   bindings, pairs, conditionals, booleans, bits, length variables, vector
   literals, indexing and slicing. Empty
   literals need an element type. Unsupported forms and unproved obligations
   report source spans. Overloaded numerals, including active `0b` and `0x`
   tokens, require a numeral instance. A linker can also insert checked Core
   subterms directly at `Expr.leaf`.
4. [Scheme.body?](../../../Silmaril/Logic/Lem/Numeric/Link/Defs.lean) returns
   a concrete scheme and `Elaboration.Body`. Alternatively, `Scheme.definitions`
   supplies a conservative Core batch over **all** admitted instances. Its
   identities retain the assignment even when the type alone cannot recover
   it, as in `val size : forall ''n. nat`. The [model law](../../../Silmaril/Logic/Lem/Numeric/Link/Thms.lean)
   identifies each added symbol with the independently interpreted body.

The adapter uses `Source.checkIn` with a checked, scope-dependent resolver.
In a symbolic body, constructor patterns, record operations and recursion
require further elaboration. Unsupported
forms fail explicitly. [Rank-one inference](lem-inference.md) can check
ordinary instances after specialization.

## Vector and word semantics

The [initial environment][initial] gives `bit` its own nominal head and
`vector` one type slot followed by one length slot. `Vector.types T` interprets
a bit by a Boolean and a vector by a function on `Fin width`. It preserves
the caller's interpretation of other heads. [Vector.family and info?](../../../Silmaril/Logic/Lem/Numeric/Vector/Thms.lean)
supply the positional operations and laws for the [pattern resolver](lem-patterns.md).

- A literal has its source length and order. Element access requires `i < width`.
- A slice requires `lo ≤ hi ≤ width`. Position `j` reads position `lo + j`,
  with `j < hi − lo`. The equation `lo + count = hi` excludes reversed
  endpoints and permits the full vector and an empty slice at the end.
- [Word.bits](../../../Silmaril/Logic/Lem/Numeric/Word/Thms.lean) is an
  injective LSB-first view of `BitVec w`. [Machine_word.word_extract][word]
  uses inclusive endpoints. For `lo ≤ hi < w`, `eval_extract` proves agreement
  at count `hi − lo + 1`. `extract_concat` proves the library's three-way
  split and reassembly for every 16-bit input. These laws concern fixed-size
  views. [`mword 'a`](lem-words.md) has a type parameter and a separate
  `Size` mechanism.

[Expr.eval_lower](../../../Silmaril/Logic/Lem/Numeric/Expression/Thms.lean)
equates Core evaluation with direct positional semantics. It requires an
admitted assignment and scheme-preserving inclusions whose model reducts
agree with `Core.Data.model` and `Vector.model T`. It works for every type
environment and local valuation. [Expr.hol_eval_iff and hol_sound](../../../Silmaril/Logic/Lem/Numeric/ToHOL/Thms.lean)
give exact evaluation in induced internal HOL models and transfer a kernel
proof with true premises at the chosen assignment. All-size consequence
requires certificates for all admitted assignments.

Under the same model hypotheses, `Expr.eval_index_slice` equates the
lowered slice access and direct access at `lo + j`. It requires the
slice equation, its end bound and `j < count`. `slice_index_bound`
derives the direct bound from these three obligations.

## Upstream and foreign targets

The reference is [rems-project/lem at 3802cb04][lem]. Its [Ott rules][ott]
give strict index and slice bounds and width `hi − lo`. The
[implementation][checker] uses [weak bounds][range] for both operations.
The embedding takes the strict element bound required by array access and
the implementation's weak slice bounds. It makes no equivalence claim for
upstream acceptance or generated target code.

The [differential runner](../../../tests/lem/numeric.py) checks a
disagreement within the pinned Isabelle translation.

```lem
val head : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
let head v = v.[0]
```

The source environment reports an element result. The generated
`definition head` has a vector result. In
[`target_syntax.ml`][operandType] the pattern binds the operand as
`e`, shadowing the whole expression. The rebuilt access receives
`exp_to_typ e`, which [`mk_vaccess`][accessType] stores as its type.
The slice branch uses the same operand annotation. In a temporary
build, renaming only the index operand restored the result `bool`
for `let pick (v : vector bool 2) = v.[1]`. The numeric model laws
do not verify the emitted theory or its use of length placeholders.

[operandType]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target_syntax.ml#L320-L325
[accessType]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast.ml#L2246-L2261

| Target | Evidence and remaining obligation |
| --- | --- |
| OCaml | The [rewrite][trans] passes both endpoints. The [helper][ocaml] calls `Array.sub` with a start and a count. Link the missing vector helpers, convert the endpoint to a count, preserve lengths in the array representation and check integer bounds. The [word helper][ocamlword] passes `i+1` as a bit count in `word_getBit`, so single-bit behavior also needs checking. |
| HOL4 and Isabelle/HOL | The [selector implementation](#vector-operations-without-imported-constants) realizes numeric vectors in the embedded target models. External library representations need their own correspondence proofs. [Machine_word][word] maps extraction to HOL4's high/low order and Isabelle's low offset with width from the result type. Prove the required positive width, size interpretation, result width and bit order for each target. |
| Coq | The [printer][coq] emits `vector_index` and `vector_slice`. Their definitions and laws, including endpoint conversion and bounds, need independent justification. |

## Reproduction

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Numeric +Silmaril.Logic.Lem.Numeric.Adapter.Tests +Silmaril.Logic.Lem.Numeric.Adapter.Examples'
lake build --wfail +Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Tests +Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
lake build --wfail +Silmaril.Logic.Lem.Numeric.Adapter.Constrained.ResultTests +Silmaril.Logic.Lem.Numeric.Adapter.Constrained.KeyTests +Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms +Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests +Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Adapter.Thms
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Adapter.Examples
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms
lake build --wfail +Silmaril.Logic.Lem.Numeric.Shallow.Matrix +Silmaril.Logic.Lem.Numeric.Shallow.Diagonal
lake build --wfail +Silmaril.Logic.Lem.Numeric.Shallow.RealizationTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.RealizationTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.Diagonal
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.Application
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.Matrix
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
lake build --wfail +Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests +Silmaril.Logic.Lem.Numeric.Shallow.EliminationTests
lake build --wfail +Silmaril.Logic.Lem.Numeric.Vector.Church.Whole
lake env leanchecker --fresh Silmaril.Logic.Lem.Numeric.Shallow.EliminationTests
python3 -B tests/lem/numeric.py
```

The [regressions](../../../Silmaril/Logic/Lem/Numeric/Tests.lean) parse whole
files, specialize, recheck in Inference, and evaluate Core definitions.
The [linker regressions](../../../Silmaril/Logic/Lem/Numeric/Adapter/Tests.lean)
also run that corpus and five unmodified [upstream bindings][fixture]
together. They cover imports, shadowing, target selection, hidden sizes,
aliases and uses of a single family at several widths. A
[kernel theorem](../../../Silmaril/Logic/Lem/Numeric/Adapter/Examples.lean)
computes a named assertion from parsed slice and index syntax.
The [Matrix development](../../../Silmaril/Logic/Lem/Numeric/Shallow/Matrix.lean)
certifies the parse, the successful standard link and the exact profile
of `Matrix.cell` on both target selections. For arbitrary natural
arguments `[s, w, i, j]` and Core element type `a`, the explicit import
succeeds exactly when `i < w`, `j < s` and the requested type is
`vector a (s*w) -> a`. `Matrix.value` proves that the entire function
returns `xs[s*i+j]` for arbitrary carriers and inputs. `Matrix.imported`
gives the same equation for any typed client. The kernel identifies the
actual final world with the specified batch. The realization law then
handles the type-model transport. `Matrix.hol4` and `Matrix.isabelle`
compare that export with a compiled row slice followed by a column
access, under the same bounds and with no free correctness premises.

The optional [replay](../../../tests/lem/numeric.py) checks the binding text,
compares 27 typing decisions with Lem's identity backend, checks its
behavior on symbolic products and probes the standalone OCaml helper. It needs Git,
Python 3, OCaml, ocamlbuild, ocamlfind and Zarith. A local Lem Git checkout
can be supplied as its argument.

Seventeen acceptance decisions agree. Lem accepts the unsafe `atEnd` and rejects
`nth`, `cut`, `pick` and the explicitly specified `test19` on constraints.
Both checkers accept the five original bindings together. Adding a
concrete call to `test19` with an expected result width is also rejected
by Lem. The [eleven range cases](../../../Silmaril/Logic/Lem/Numeric/Adapter/Standard/Tests.lean)
include two agreements on success, for a nonempty vector and a
nominal conversion using transitive width equality. Both reject five
negative controls. With only an inequality on the nominal input,
the embedding rejects the conversion in the definition. Lem rejects
the later assertion for free type variables. Lem rejects `sumIndex`, `sumSlice`, `sumCall`
and `scaledIndex` on constraints. The embedding proves the bounds and
evaluates the clients. It also checks the call across `Standard.linkAfter`.
The OCaml backend cannot resolve
`Vector.vector_slice` in the standalone `middle` example. The replay checks
that failure and the difference between passing endpoint 2 and count 1.
These observations cover the given fixtures. They do not certify the parser,
the other backends or an external prover.

The same replay runs all 22 assertions in [`Bool`][bool] and imports the
[`Eq` declaration and Boolean instance][basic] from `Basic_classes`
on both prover targets through `Standard.linkSources` and `Standard.linkAfter`.
It checks the quoted declaration bodies against
the pin and compares [six clients](../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Tests.lean)
with Lem's identity backend using its complete library. Four decisions
agree. Lem accepts the unsafe weak index bound and rejects forwarding
the slice `v.[1 .. 2]` under a width of at least two. The embedded replay
selects lines 5, 22–25 and 275–278 of `Basic_classes.lem`. It exercises
defaults and target replacements separately. It does not realize that
file's structural comparator or undefined foreign orderings.

On eight additional vector inputs and the class client `rowEq`, Lem
aborts with exit code 2 at the [variable-product case of its
normalizer][product]. The replay reports these failures separately.
The embedding evaluates direct and sliced access, a call through a named
product width, a suffix in a sized datatype and a class comparison on a
row. It rejects weak row and column bounds, a partial row and an
ambiguous zero-stride call. The two explicit zero-stride specializations
return different counts at the same erased type. These variable products
extend the behavior of the pinned checker.

| Reference file | SHA-256 |
| --- | --- |
| [`library/basic_classes.lem`][basic] | `5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79` |
| [`library/bool.lem`][bool] | `f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db` |
| [`src/initial_env.ml`][initial] | `f5f8ef9131b7233a9b8c349d90a3e2c4b0fb6d9afe5bb988583e70f56e87f4b8` |
| [`language/lem.ott`][ott] | `63772b4c842d34e76cffb76b9a27ea75afe6605f163187db5977a13a66bdde43` |
| [`src/typecheck.ml`][checker] | `c47e5d1b50a4cd1765178f307405144eb3be8ddb03d23b8cd044e0085ea00ff0` |
| [`src/types.ml`][range] | `1dd86f658e7e6fa9ab14624525bcb256c73127e20eb3107c81a465a727dd522f` |
| [`library/machine_word.lem`][word] | `26b102c08b60002a26aa6443024a39aab900c23b5b02f7a26d00105cd8a730dd` |
| [`src/trans.ml`][trans] | `e9f209712968fc3d81bd2983b9cdddee169afda3446a5ec1d0f2575c2bc6f3bf` |
| [`ocaml-lib/vector.ml`][ocaml] | `733fd600992f369678c6215d1da9f47ce996b6725302b4c53945244d5edcf458` |
| [`ocaml-lib/lem.ml`][ocamlword] | `57eea40283e308feaa25540f546053446621383131f9094dcd72f826a32fcbee` |
| [`src/coq_backend.ml`][coq] | `5e36a76f67732453443de12cb0718cc995ed8431f62c9d757a736d1f58247bee` |
| [`library/num.lem`][natnumeral] | `68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22` |
| [`tests/ident_backend/basic_pats.lem`][pats] | `9355fd75c282ce34022052c7b31c3c8e781c73bf25904c3328dc15fbd2e33f98` |
| [`tests/ident_backend/basic_type.lem`][fixture] | `a14179d262ccd3defc471f4bbc223a52ef3060a24eae31e28f391c14b27ed96e` |

[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[initial]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/initial_env.ml#L67-L87
[ott]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/language/lem.ott#L2105-L2120
[checker]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1355-L1382
[range]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1508-L1514
[product]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1143-L1163
[word]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1448-L1508
[trans]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L1041-L1072
[ocaml]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/ocaml-lib/vector.ml#L29-L35
[ocamlword]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/ocaml-lib/lem.ml#L194-L202
[coq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/coq_backend.ml#L992-L1005
[fixture]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_type.lem#L35-L51

[numeral]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L33-L35
[natnumeral]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L233-L241
[pats]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_pats.lem#L41-L52
[typedefs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_typedefs.lem#L10-L14
[lexbits]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll#L250-L257
[exprfixture]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem#L108-L138

[sizeddecls]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_type.lem#L7-L9
[sizecompare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1294-L1322
