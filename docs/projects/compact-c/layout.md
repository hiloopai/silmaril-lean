# Compact C layout and pointers

This prototype implements the C2 layout workstream using the shared Flow
interface.
[Flow architecture](architecture.md) · [Workstream contract](workstreams.md)

## Model and entry contract

The target is the Lean port of Cerberus at
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`.
`Mem.Concrete.typeLayout` and `memberOffsets` follow the pinned OCaml
`DefaultImpl` layout routines. Signed char has size
and natural alignment 1, and signed int has size and natural alignment 4.
The two-member slab has size 8 and alignment 4. Adding a trailing signed char
at byte 8 starts a third four-byte span and gives the padded fixture size 12.
The signed-int member starts at byte 4 in both slabs. Compact size observations
denote LP64 `size_t` values, which are unsigned long in the explorer target
profile.
[Cerberus pin](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a) ·
[Cerberus layout port](../../../Silmaril/Raw/Cerberus/Mem/Layout.lean) ·
[Layout definitions](../../../Silmaril/Compiler/C/Compact/Layout/Defs.lean) ·
[Explorer target profile](../../../Silmaril/Compiler/Native/TargetCoherence/Defs.lean)

| Operation | Admitted input | Outside the prototype |
| --- | --- | --- |
| Member read | A supplied live object ID, matching nominal tag and slab schema, named direct field and initialized signed observation in range | Null or absent provenance, wrong tag/schema, missing member, uninitialized data, bit-fields, unions, flexible arrays, packed or explicitly aligned fields, qualified/atomic access, arbitrary C alias forms |
| Layout query | `sizeof` of either complete slab, `offsetof` of a named direct field in it | Incomplete types, VLA sizes, layout attributes, arbitrary nested designators or expression `sizeof` |
| Pointer formation and load | One registered positive-length array of signed char or signed int, a stride-aligned starting displacement, a signed index and an in-range result. Formation admits the endpoint. Loading requires a strictly interior index and initialized value | Pointer/integer round trips, address aliasing, pointer subtraction/comparisons, cross-object traversal and unchecked byte offsets |
| Flow | Read-only object table, checked signed locals, sequencing, truth on signed values, one projected read followed by a related continuation | C allocation/deallocation, lifetime transitions, block cleanup, writes through pointers, scalar cast semantics |

The caller supplies the entry table. Compact storage consists of logical
object IDs, typed field or cell observations and object-relative offsets.
Absolute addresses and initialized bytes belong to the seeded C2 and Core
execution states. A struct member location retains the parent ID, nominal
tag, member path, relative byte offset and type. An array pointer retains
the array ID, element type and byte displacement within that same object.
The element index is the displacement divided by the checked stride. The
byte extent is the cell count times the stride and is capped at
`2^63 - 1`. Formation checks both
the signed index and its scaled signed displacement against the LP64
`ptrdiff_t` range before checking the sum against the closed object interval
and converting it to a natural displacement. A pointer at the endpoint can
step back into the same array. A load at that endpoint fails. Padding is
unobservable and missing cells are uninitialized. Successful compact expressions
leave the object table and locals unchanged. A Flow declaration extends only the
private slot table.

## Kernel laws and the scalar handoff

`Layout.Thms` proves size/alignment and ordered named offsets against the pinned Cerberus layout
operations for both admitted declarations and any tag symbol. The member laws
link a schema lookup to alignment and containment and derive the typed load
from a live matching entry. The arithmetic lemma `memberAddress` takes a
supplied base and the hypothesis `baseAligned : base % shape.align = 0`.
It derives alignment and containment for the member at that base. The
seeded execution checks establish alignment of their concrete extents
separately. The array laws link signed index and byte arithmetic within one
admitted extent, project a strict-interior read to its cell, preserve
pointer identity, and separate one-past formation from load
rejection. The laws quantify over entries, indices and observations. The closed model checks exercise negative steps, distinct IDs,
one-past, unaligned inputs, mismatched types or tags, overflow and missing or
uninitialized data.
[Layout laws](../../../Silmaril/Compiler/C/Compact/Layout/Thms.lean) ·
[Closed model checks](../../../examples/compiles-to/CompilesToExamples/CompactLayout/Model.lean)

`Projection.StateRel` relates an entire layout state to a one-field view
using the live object binding, tag and schema, member metadata, optional
observation and equality of the private slot stores. Values and stops relate
by equality. `projection_agrees` derives the Flow local laws from that
relation, including preservation as both sides extend the local store.
`read_continuation` then relates the result and updated state for any pair
of related continuations after a field read and checked local initialization.
The related syntax can branch, introduce declarations and return or stop.
The closed example initializes a slot from the field, branches on it and
returns it.

The survey's candidate for the first joint exercise is
`return (int)(unsigned char)p->value;`. For the same padded-struct source,
the survey observed 37 in C2 and seeded Core with the initialized `value`
field set to 37 at byte offset 4. This is a closed result for that seed.

### Proposed joint adapter

PR #5524 at `ff91b3d8b588bc17a4b92730aba287c08cc38fa5` documents
`Expr.admit`, `defined_cast`, `observeSignedInt` and `body_run_agrees`.
The merged import is `Silmaril.Compiler.C.Compact.Scalar.Defs`.
Its `Scalar.ErasedExpr.admit` takes the scope and expected type and returns
a scoped `Expr scope ty`. Admission checks capacity,
lexical scope and the result type. `ErasedExpr.asSignedInt` specializes it
to `.int`.
[Pinned scalar notes](https://github.com/hiloopai/silmaril-lean/blob/ff91b3d8b588bc17a4b92730aba287c08cc38fa5/docs/projects/compact-c/scalars.md) ·
[Merged scalar module](https://github.com/hiloopai/silmaril-lean/blob/189fb64b393e9ca19d8f7f9a65143100a52119cf/Silmaril/Compiler/C/Compact/Scalar/Defs.lean) ·
[Merged scalar notes](https://github.com/hiloopai/silmaril-lean/blob/043b047c3c2287cf1163977697bbda94aa763bc0/docs/projects/compact-c/scalars.md)

Admit `.cast .int (.cast .uchar (.slot .int 0))` with
`ErasedExpr.asSignedInt [.int]`. The continuation takes a successful
layout value `.signed .sint n` and evaluates the admitted expression with
`Scalar.Env.ofRead` over a function that returns `some n` at slot 0 and
`none` elsewhere. The slot binds the signed 32-bit field observation
for this evaluation alone. `Expr.eval_erase` relates this evaluation to
the pure `ErasedExpr.eval` reader interface. The continuation returns
the signed-int result with its input state. Give layout stops and scalar
`C0.Stop` values separate constructors in a sum, and use the layout
type-mismatch stop for an unexpected input value tag.

The proposed boundary theorem is `Flow.Step.Agrees view.StateRel Eq Eq` between
`Layout.semantics.eval (.member view.ref view.field)` and
`view.semantics.eval .read`, each bound to this continuation with stops
lifted into the same sum. Use `projection_agrees` for the first steps.
Equal signed field values give identical slot readers, so the continuation
preserves `view.StateRel` on success and propagates equal stops.
`Flow.Step.Agrees.bind` gives agreement of the composed steps.
[`Flow.Step.Agrees.bind`](../../../Silmaril/Compiler/C/Flow/Thms.lean) ·
[`projection_agrees`](../../../Silmaril/Compiler/C/Compact/Layout/Thms.lean)

For the successful fixture, discharge the dynamic premises separately
from admission. The initialized slot must yield an in-range signed
`int` value `n`. Apply `Scalar.Expr.defined_cast` to each cast. The
inner operand must evaluate to `n` and satisfy `.uchar.castDefined n`.
The inner cast must produce `m` with `.int.castDefined m` for the outer
cast. The scalar bounds give `0 ≤ m ≤ 255` for the successful unsigned
cast. The seed-37 check establishes `n = m = 37` and expects 37 from the
composed step.

For a scalar body check, seed a fresh scalar activation with the single
typed slot `#[⟨.int, n⟩]` and return the admitted expression's erasure
in a body with an empty declaration list. Its scope is `[.int]` and its
slot count and expression depth are within the scalar limits.
`Scalar.Expr.eval_flow` links the pure continuation to the scalar
expression step in this activation. Apply `Scalar.observeSignedInt` to the
body result and expect `.ok (some 37)` at the seed. Fallthrough maps to
`.ok none` and a stopped body propagates its stop.

`Scalar.body_run_agrees` can compare the scalar body with a matched body
that adds a final same-type cast. Use equal scalar entries, matched empty
declaration lists and `ErasedExpr.Rel.castSelf` with room for the extra
cast. This establishes agreement on typed returns, fallthrough, final
slot state and stops before projection. The field-read handoff concerns
one normalized activation with a fixed live-object table and append-only
scalar slots.

For the scalar-to-C0 check, `Scalar.Expr.eval_toAil` applies to the canonical slot
cast when slot 0's symbol reads as `n` in the C0 frame and environment,
the scalar evaluation succeeds, and fuel is at least the cast tree's
depth of 3. The full same-source C2 and seeded Core runs remain separate
fixture checks. Their entry witness links the live compact object ID and
nominal tag to the aligned 12-byte C2 extent and the live Core allocation.
The Core parameter's stored pointer must carry that allocation ID and
refer to its base. The witness matches the initialized signed-int
observation at the direct `value` field path, offset 4 within each object.
The scalar slot contains this observed integer, while the provenance
witness stays with the layout entry.
[Merged scalar theorems](https://github.com/hiloopai/silmaril-lean/blob/043b047c3c2287cf1163977697bbda94aa763bc0/Silmaril/Compiler/C/Compact/Scalar/Thms.lean)

The joint fixture must pin the Core runtime in its execution record.
Use the corrected explorer runtime or explicitly identify the chosen
runtime and limit the observation to that configuration. A run with a
captured runtime is evidence for that runtime. The scalar workstream tracks
the explorer conversion mismatch and correction in PR #5526. The layout
laws apply independently of this runtime choice.
[Explorer conversion work #5526](https://github.com/hiloopai/silmaril-lean/pull/5526) ·
[`ElabAil` runtime configuration](../../../Silmaril/Project/Shapes/C/Defs.lean) ·
[Scalar workstream](workstreams.md)

## Exact source and model checks

| Input | Route | Result |
| --- | --- | --- |
| [`member.c`](../../../examples/compiles-to/compact-layout/member.c) | `FrontendAil` → fixture member projection → layout evaluation | `signed int 37` |
| Same member source | C2 execution via `FrontendAil` → `C2.prepare` / `C2.callFn` at fuel 80 with a seeded flat-memory entry | `37` |
| Same member source | Actual explorer elaboration via `FrontendAil` → `ElabAil` with its constructed runtime | Kernel-checked equality with the quoted Core bindings |
| Quoted member Core | Seeded Core execution of the procedure body with choice 0 and fuel 200 | `37`, 102 transitions |
| [`sizeof.c`](../../../examples/compiles-to/compact-layout/sizeof.c) | Structural check via `FrontendAil` → exact returned `sizeof` node → `typeLayout` | 12 bytes, matching compact |
| [`offsetof.c`](../../../examples/compiles-to/compact-layout/offsetof.c) | Structural check via `FrontendAil` → exact returned `offsetof` node → `memberOffsets` | 4 bytes, matching compact |
| Same two query sources and [`offset.c`](../../../examples/compiles-to/compact-layout/offset.c) | Actual explorer elaboration via `FrontendAil` → `ElabAil` | Typed Ail obtained for all three sources. Explorer elaboration refuses each input before execution |
| [`array-read.sexp`](../../../examples/compiles-to/compact-layout/array-read.sexp) and [`array-past.sexp`](../../../examples/compiles-to/compact-layout/array-past.sexp) | Standalone compact-model inputs with `arrayEntry` from `Model.lean` | Kernel checks return signed int −7 and form the one-past pointer at displacement 12. Loading that endpoint gives `outOfBounds` |

The two array S-expressions have model-state inputs only. The separate
`offset.c` source checks elaborator coverage. The C2 and Core runs
reproduced below exercise the member read.

The direct `offsetof` spelling is the frontend's keyword form. The two
query expressions reach the elaborator's unsupported expression-form case.
The pointer addition reaches the direct scalar arithmetic operand guard.
`elabRefusals` records the exact diagnostics. These refusals happen after
successful C parsing and typing and report coverage gaps in the Lean
Ail-to-Core port. The scalar fixture's unported `float_of_string`
diagnostic has the same status. A C undefined behavior judgment requires
separate semantic evidence.
[Scalar rejection fixtures](scalars.md#wire-fixtures-and-execution)

The same exact member Ail supplies the function and struct tag for both the
compact projection and the seeded C2 call. The seed values are `prefix = -3`,
`value = 37`, and `tail = 9`. The compact object ID 0 denotes the aligned
12-byte C2 extent returned by the flat allocator. The Core binding maps it
to live allocation ID 7 at byte address 8192. Core's separate parameter
allocation ID 0 at 12288 stores an allocated pointer with provenance 7 and
the exact target tag. `entriesRelated` checks the allocation metadata and
pointer load, then independently reads each initialized typed field at its
relative byte offset in C2 and Core and compares it with the compact
observation. Core starts after caller-side parameter setup and uses
`Core.Dynamics.run` at that procedure entry. The closed return comparison
is for that seed and bounded scheduler run.

`Checks.lean` binds the fixture's generated compact expression and origin sidecar to the
quoted Ail. In `(member 0 1 padded value)`, object ID 0 comes from the
fixture's seeded binding for `p`. Tag 1 comes from the matched Ail struct
tag. That pair names the object selected by the seed. The origin table
uses the actual member-expression location for
compact occurrence 0. `elaboratesMember` proves the exact Ail-to-Core
elaboration equality. The compiled frontend guard compares source-derived
bytes to the quoted Ail artifact. A separate compiled guard checks the entry
relation and the three execution observations. An entry-parametric C2/Core
bridge would need a
simulation relating distinct live object IDs to C2 regions and Core allocation
provenance, and preservation of the typed subobject relation through parameter
setup, member-address evaluation and all admitted continuations and schedules.
[Seeded fixture and routes](../../../examples/compiles-to/CompilesToExamples/CompactLayout/Fixture.lean) ·
[Exact artifact and route checks](../../../examples/compiles-to/CompilesToExamples/CompactLayout/Checks.lean)

## Reproduction

Run from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail Silmaril.Compiler.C.Compact.Layout.Thms \
  Silmaril.Compiler.C.Compact.Layout.Codec CompilesToExamples.CompactLayout.Checks

fixture=examples/compiles-to/compact-layout
out=$(mktemp -d)
lake env lean -DwarningAsError=true --run "$fixture/Regenerate.lean" "$out"
python3 -I "$fixture/manifest.py" "$out" > "$out/explorer.json"
for artifact in "$out"/*; do cmp "$artifact" "$fixture/${artifact##*/}" || exit; done

for mod in Silmaril.Proofs.Compiler.C.CompactLayout \
  Silmaril.Compiler.C.Compact.Layout.Thms \
  CompilesToExamples.CompactLayout.Model CompilesToExamples.CompactLayout.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean -DwarningAsError=true \
    tools/compiler-explorer/Replay.lean || exit
done

python3 -I tools/compiler-explorer/cexplorer.py ingest "$out/explorer.sqlite" "$fixture/explorer.json"
python3 -I tools/compiler-explorer/cexplorer.py serve "$out/explorer.sqlite"
```

The standalone explorer manifest hashes the exact member source, typed Ail,
Core, compact expression and origin sidecar. It supplies a preview with
selectable artifacts. It has no proof badge because the existing explorer
evidence families bind different artifact roles and statements. The Lean
checks and replay above provide the evidence for this dialect.
