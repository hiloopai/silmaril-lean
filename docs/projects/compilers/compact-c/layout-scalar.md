# Compact C field read followed by scalar casts

The generic adapter runs a Layout member read and checks a Scalar expression
for the lexical scope `[.int]` and requested result type. Its first step
maps Layout stops to `Sum.inl`. Admission and evaluation failures use
`Sum.inr` with the Scalar `C0.Stop`. A successful read must carry
`.signed .sint n` and supplies the mathematical value to slot 0.
[Adapter definitions](../../../../Silmaril/Compiler/C/Compact/LayoutScalar/Defs.lean)

`EntryRel` requires a live object binding at the projected ID, matching
nominal tag and slab schema, the field's schema metadata, an initialized
in-range signed-int value, and an aligned object base. It also relates the
Layout slots and fixes the projected Scalar activation to the initialized
`#[⟨.int, n⟩]`. `memberEntry` derives the exact field location and
observation, the field address's alignment, and containment in the object's
extent. The byte base is an entry parameter. The Layout table indexes live
objects by identity.
[Public theorems](../../../../Silmaril/Compiler/C/Compact/LayoutScalar/Thms.lean)

The read law uses `Layout.projection_agrees`. The continuation proof derives
the slot reader from the typed activation and uses `Scalar.admit_sound` and
`Scalar.Expr.eval_flow` to relate typed evaluation to Scalar Flow. This
derives the same typed result or Scalar stop while retaining the projection
and scalar slots on success. `Flow.Step.Agrees.bind` composes the two laws.
`run_readonly` gives equality of the entire final and initial Layout states
on success. The interface covers a read-only activation and its single
handoff slot. C block cleanup and object lifetime transitions are outside
that interface.
[Composition proof](../../../../Silmaril/Proofs/Compiler/C/CompactLayoutScalar/ReadCast.lean)

## Worked source

The fixture recognizes the original typed member operand and the two typed
cast nodes in `return (int)(unsigned char)p->value;`. The compact model
proves admission, successful evaluation of the initialized slot, and
`Scalar.Expr.defined_cast` premises for both casts. For every representable
signed-int seed `n`, the inner result is `n % 256`. Its range `[0, 255]`
establishes definedness of the outer cast back to signed `int`.
[C source](../../../../examples/compiles-to/compact-layout-scalar/field-cast.c) ·
[Compact checks](../../../../examples/compiles-to/CompilesToExamples/CompactLayoutScalar/Model.lean)

The runner checks the same padded slab in all three entries. The extent is
12 bytes with alignment 4 and the signed `value` field starts at offset
4. The prefix and tail hold `-3` and `9`. The exact typed Ail supplies
the function and tag. C2's argument points to its aligned live flat-memory
extent. The compact object ID is 7. Core allocation 7 has base 8192 and the
same tag. Core parameter allocation 0 at 12288 stores the typed pointer to
that base with provenance 7. The runner checks the actual signed-int field
load, live extent and initialized fields before and after execution. Padding
is outside the observation.
[Seed and execution](../../../../examples/compiles-to/CompilesToExamples/CompactLayoutScalar/Fixture.lean)

| Initialized field | Compact | Projected Flow | C2 | Corrected Core |
| ---: | ---: | ---: | ---: | ---: |
| 37 | 37 | 37 | 37 | 37 |
| -1 | 255 | 255 | 255 | 255 |
| 300 | 44 | 44 | 44 | 44 |

The fixture pins the Explorer's constructed `Shapes.C.Runtime.linuxLP64`
and its `ElabAil` entry at [#5526 head](https://github.com/hiloopai/silmaril-lean/commit/4a95324012cdab8324bab953a249adc158cffd52).
Main received the same runtime in [#5526](https://github.com/hiloopai/silmaril-lean/pull/5526) at
`65c88908fcdd55a699799fe5effcdf9269bb50f4`. The target is
`TargetCoherence.linuxLP64`, with empty enums and aliases and
freshness `⟨⟨[]⟩, 100, 100000⟩`. Core starts at the prepared procedure body
with scheduler choice 0 and fuel 4,000. C2 calls the same source function
with fuel 4,000. The three C2/Core observations are bounded executions.
The generic theorem applies to the compact Flow handoff.
[Exact results](../../../../examples/compiles-to/compact-layout-scalar/results.tsv) ·
[Historical Explorer diagnostic and six-seed runtime regression](https://github.com/hiloopai/silmaril-lean/blob/4a95324012cdab8324bab953a249adc158cffd52/tools/compiler-explorer/field-cast-runtime/README.md)

## Reproduce and browse

Build the library on the pinned Lean toolchain. Run the complete fixture
check in a checkout that includes the exact runtime above. The script
checks the runtime, toolchain and fixture hashes, rebuilds with warnings as
errors using the checkout's pinned Lake dependencies, and prints the
lockfile hash for the run. It regenerates
typed Ail, Core, the origin sidecar and the results byte-for-byte, ingests
the preview, and replays the new modules through the kernel. The proof
module checks that elaboration with the runtime carried by the quoted
Core document produces its exact bindings. The compiled regeneration uses
the production `ElabAil` entry on the C source.
[Lean checks](../../../../examples/compiles-to/CompilesToExamples/CompactLayoutScalar/Checks.lean) ·
[Artifact hashes](../../../../examples/compiles-to/compact-layout-scalar/SHA256SUMS)

```sh
lake build --wfail +Silmaril.Compiler.C.Compact.LayoutScalar.Thms
fixture=examples/compiles-to/compact-layout-scalar
"$fixture/check.sh"

db=$(mktemp -d)/explorer.sqlite
python3 -I tools/compiler-explorer/cexplorer.py ingest "$db" "$fixture/explorer.json"
python3 -I tools/compiler-explorer/cexplorer.py serve "$db"
```

The standalone Explorer row links the exact artifacts and results. Its
evidence list is empty. The theorem statements and replay are available
through the Lean modules above.
[Explorer manifest](../../../../examples/compiles-to/compact-layout-scalar/explorer.json)
