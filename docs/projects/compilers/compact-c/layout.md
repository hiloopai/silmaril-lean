# Compact C layout and pointers

Compact C Layout models direct struct member reads, fixed layout queries,
and bounded array pointer operations under LP64. The worked member fixture
follows `p->value` through compact evaluation, C2, and Core.
[Flow architecture](architecture.md)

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
[Cerberus layout port](../../../../Silmaril/Raw/Cerberus/Mem/Layout.lean) ·
[Layout definitions](../../../../Silmaril/Compiler/C/Compact/Layout/Defs.lean) ·
[Explorer target profile](../../../../Silmaril/Compiler/Native/TargetCoherence/Defs.lean)

| Operation | Admitted input | Outside the prototype |
| --- | --- | --- |
| Member read | A supplied live object ID, matching nominal tag and slab schema, named direct field and initialized signed observation in range | Null or absent provenance, wrong tag/schema, missing member, uninitialized data, bit-fields, unions, flexible arrays, packed or explicitly aligned fields, qualified/atomic access, arbitrary C alias forms |
| Layout query | `sizeof` of either complete slab, `offsetof` of a named direct field in it | Incomplete types, VLA sizes, layout attributes, arbitrary nested designators or expression `sizeof` |
| Pointer formation and load | One registered positive-length array of signed char or signed int, a stride-aligned starting displacement, a signed index and an in-range result. Formation admits the endpoint. Loading requires a strictly interior index and initialized value | Pointer/integer round trips, address aliasing, pointer subtraction/comparisons, cross-object traversal and unchecked byte offsets |
| Layout Flow | Read-only object table, checked signed locals, sequencing, truth on signed values, one projected read followed by a related continuation | C allocation/deallocation, lifetime transitions, block cleanup, writes through pointers |

The caller supplies the entry table. Compact storage consists entirely of
logical object IDs, typed field or cell observations, and object-relative
offsets. Absolute addresses and memory bytes belong to the seeded C2 and
Core execution states. A struct member location retains the parent ID,
nominal tag, member path, relative byte offset, and type. An array pointer
retains the array ID, element type, and byte displacement within that object.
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

## Layout laws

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
[Layout laws](../../../../Silmaril/Compiler/C/Compact/Layout/Thms.lean) ·
[Closed model checks](../../../../examples/compiles-to/CompilesToExamples/CompactLayout/Model.lean)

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

## Read a field and cast it

In the joint fixture, `return (int)(unsigned char)p->value;` reads the
initialized signed `int` value `n` into a private Scalar slot. The fixture checks
static admission and both dynamic cast premises. The unsigned cast computes
`n % 256`, which fits in the outer signed `int`. Compact evaluation,
projected Scalar Flow, C2, and Core all return 37, 255, and 44 for seeds 37,
−1, and 300 in the recorded bounded runs.
[Worked C source](../../../../examples/compiles-to/compact-layout-scalar/field-cast.c) ·
[Joint fixture and reproduction](layout-scalar.md)

`LayoutScalar.run_agrees` uses `Flow.Step.Agrees.bind` to compose the
checked read with an admitted Scalar continuation over one signed-int slot.
`EntryRel` supplies a live object ID, matching nominal tag and slab schema,
member metadata, an aligned base, and the same initialized in-range integer
in the field projection and the typed slot. The composed steps agree on
the typed result or stop and preserve `EntryRel` on success. Layout and
Scalar stops carry separate tags. The generic theorem covers the compact
Flow handoff, and `run_readonly` preserves the complete Layout state on
success.
[Adapter and entry relation](../../../../Silmaril/Compiler/C/Compact/LayoutScalar/Defs.lean) ·
[Agreement and preservation theorems](../../../../Silmaril/Compiler/C/Compact/LayoutScalar/Thms.lean)

## Exact source and model checks

| Input | Route | Result |
| --- | --- | --- |
| [`member.c`](../../../../examples/compiles-to/compact-layout/member.c) | `FrontendAil` → fixture member projection → layout evaluation | `signed int 37` |
| Same member source | C2 execution via `FrontendAil` → `C2.prepare` / `C2.callFn` at fuel 80 with a seeded flat-memory entry | `37` |
| Same member source | Actual explorer elaboration via `FrontendAil` → `ElabAil` with its constructed runtime | Kernel-checked equality with the quoted Core bindings |
| Quoted member Core | Seeded Core execution of the procedure body with choice 0 and fuel 200 | `37`, 102 transitions |
| [`sizeof.c`](../../../../examples/compiles-to/compact-layout/sizeof.c) | Structural check via `FrontendAil` → exact returned `sizeof` node → `typeLayout` | 12 bytes, matching compact |
| [`offsetof.c`](../../../../examples/compiles-to/compact-layout/offsetof.c) | Structural check via `FrontendAil` → exact returned `offsetof` node → `memberOffsets` | 4 bytes, matching compact |
| Same two query sources and [`offset.c`](../../../../examples/compiles-to/compact-layout/offset.c) | Actual explorer elaboration via `FrontendAil` → `ElabAil` | Typed Ail obtained for all three sources. Explorer elaboration refuses each input before execution |
| [`array-read.sexp`](../../../../examples/compiles-to/compact-layout/array-read.sexp) and [`array-past.sexp`](../../../../examples/compiles-to/compact-layout/array-past.sexp) | Standalone compact-model inputs with `arrayEntry` from `Model.lean` | Kernel checks return signed int −7 and form the one-past pointer at displacement 12. Loading that endpoint gives `outOfBounds` |

The two array fixtures are model-only, with the compact S-expressions and
`arrayEntry` as their sole inputs. The separate `offset.c` source stops at
the pointer-addition elaboration guard. The C2 and Core executions in this
guide are member reads.

`sizeof.c`, `offsetof.c`, and `offset.c` all parse and type-check to Ail.
The direct `offsetof` spelling uses the frontend's keyword form. The query
expressions reach the elaborator's unsupported-expression diagnostic, and
pointer addition reaches its direct scalar arithmetic operand guard.
`elabRefusals` records these coverage limits in the Lean Ail-to-Core port.
A C undefined behavior judgment is a separate semantic question.
[Elaboration checks](../../../../examples/compiles-to/CompilesToExamples/CompactLayout/Checks.lean)

The exact typed Ail supplies the function, the `value` member path, and the
matched nominal struct tag, numbered 1 in this Ail. The fixture supplies
the binding for `p` that chooses live compact object ID 0. That entry has tag 1 and schema `padded`,
giving `(member 0 1 padded value)`. The initialized fields are
`prefix = -3`, `value = 37`, and `tail = 9` at byte offsets 0, 4, and 8.
The same compact object denotes a 12-byte C2 extent with alignment 4,
returned by the flat allocator, and maps to live, unexposed Core allocation
7 at byte address 8192. Core's separate eight-byte parameter allocation 0 at
12288 stores a typed pointer to that base with provenance 7 and the exact
target tag.

`entriesRelated` checks allocation metadata, alignment, and the stored
pointer, then compares each initialized typed field in C2 and Core with
the compact observation. Core starts at the procedure entry after caller-side
parameter setup. The return comparison covers this seed and schedule.

`Checks.lean` binds the compact expression and origin sidecar to the
quoted Ail. The sidecar uses the member-expression location for compact
occurrence 0. `elaboratesMember` proves the exact Ail-to-Core elaboration
equality with the Core capture under the Explorer LP64 runtime. The compiled
frontend check compares source-derived Ail with the quoted artifact. A
separate check verifies the entry relation and the three execution
observations.
[Explorer LP64 runtime correction](https://github.com/hiloopai/silmaril-lean/pull/5526) ·
[Seeded fixture and routes](../../../../examples/compiles-to/CompilesToExamples/CompactLayout/Fixture.lean) ·
[Exact artifact and route checks](../../../../examples/compiles-to/CompilesToExamples/CompactLayout/Checks.lean)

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

The standalone Explorer manifest hashes the member source, typed Ail, Core,
compact expression, and origin sidecar. The preview makes these artifacts
selectable. The current manifest has an empty obligations list. The Lean
checks and replay above verify the fixture.
[Standalone Explorer manifest](../../../../examples/compiles-to/compact-layout/explorer.json)
