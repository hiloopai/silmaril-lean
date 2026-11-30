# SQLite 3.54.1 diagnostic leaves, batch B

The two x86-64 ELF shared objects use the diagnostic `-O2 -fno-inline`
profile. The certificates apply to the exact symbol at the listed
link-time entry, with a caller-supplied load bias.
[Extraction pins at the audit commit][audit] · [Fixture PR #5510][fixture]

| Symbol | GCC entry | Clang entry | Shared contract | Max retirements, GCC / Clang |
| --- | ---: | ---: | --- | ---: |
| `sqlite3AbsInt32` | `0xf1b0` | `0x2bfa0` | Signed EDI absolute value in EAX, saturating `INT_MIN` to `INT_MAX` | 9 / 7 |
| `sqlite3HexToInt` | `0xf160` | `0x48e10` | ASCII hex digit in EDI to its value in AL | 7 / 7 |
| `walFramePage` | `0x10770` | `0x25d60` | The LP64 frame-page calculation on unsigned EDI, observed in EAX | 4 / 5 |

Both `int` results cover every 32-bit argument pattern. The hex domain is
`0..9`, `A..F` or `a..f`. The high bits of incoming RDI and the entry
flags may be arbitrary. Each call requires the SysV AMD64 entry stack
alignment, a backed and readable eight-byte little-endian return slot,
a lower-canonical return address and nonwrapping lower-canonical code and
stack spans. The executable mapping has to supply the verified body bytes.
The proofs stop on the first near return and preserve all modeled memory,
FS base and registers outside RAX, RCX, RDX and the prescribed eight-byte
RSP increment. They retain each body's modeled register and flag
transitions and require only the return-slot data read. There are no
object loads, so no object validity or disjointness assumptions apply.
Permissions for instruction fetch and for the return load must each hold
even if those spans overlap.

For `walFramePage`, the `u32` input first adds 4096 modulo 2^32.
The next subtraction uses 64-bit `size_t` arithmetic. The result of
dividing by 4096 is narrowed to EAX using the pinned compilers' `int`
representation. For usual frame numbers up through `0xffffefff` this
is `(iFrame + 33) / 4096` with unsigned integer division. The Lean spec
also covers wrapped intermediate values. LEA calculates an integer
and has no data access. The upper RAX bits can differ between compilers.

The three pairs differ in reachable operations. Abs uses a sign branch
in GCC and conditional moves in Clang. Hex uses a scaled LEA in GCC
and two shifts plus an AL write in Clang. The frame-page code uses SUB
in GCC and a loaded immediate plus ADD in Clang. Reachable instruction
streams use instruction ordinals for direct branch destinations and
omit NOPs. `jsonHexToInt` contributes zero coverage. It shares the GCC
extent and has the same body at a separate Clang extent.

## Shared result proofs

The image validations conclude a first return whose observed value is the
normalized evaluator. They keep each body's retirement bound, fetch and
return-slot requirements, memory frame, and register and flag transitions.
All six validations admit every EDI bit pattern. Only the downstream hex
theorem needs the ASCII guard.

| Symbol | GCC validation | Clang validation | Shared downstream theorem |
| --- | --- | --- | --- |
| `sqlite3AbsInt32` | `absGcc_validates` | `absClang_validates` | `absEval_sound` |
| `sqlite3HexToInt` | `hexGcc_validates` | `hexClang_validates` | `hexEval_sound` |
| `walFramePage` | `walGcc_validates` | `walClang_validates` | `walEval_sound` |

All names are in `Silmaril.Elf.Corpus.SqliteDiagnosticB`. `absEval` selects
an EAX value using the sign bit and the minimum operand check.
`absEval_sound` relates those tests and wrapping negation to the signed
integer cases of the C contract. The `--check-c-abs` audit also composes it with the
generated C-body theorem `Silmaril.Compiler.C.PureSpec.Sqlite.abs_checked`.
[C source proof #6335](https://github.com/hiloopai/silmaril-lean/pull/6335)

`hexEval` adds a correction selected by bit 6 and masks to four bits.
The per-image proofs validate this for arbitrary EDI, including how
Clang expands the bit through an arithmetic shift and writes AL.
`hexEval_sound` proves that the correction implements the three ASCII
digit ranges by a kernel computation over the complete 22-element
domain.

`walEval` keeps the low 44 bits of the adjusted sum before shifting,
since the EAX result observes bits 12 through 43. The individual validations
prove that GCC's subtraction and Clang's different addend produce
this same observation. `walEval_sound` proves that the 44-bit computation
agrees with independent natural-number addition, wrap, subtraction and
division at the pinned C widths.

The existing `absGcc`, `absClang`, `hexGcc`, `hexClang`, `walGcc` and
`walClang` declarations compose the corresponding validation and shared
theorem using `Correct.of_eval`. [Theorem headers][theorems]

## Replay

From the repository root on Linux x86-64, with the pinned toolchain and
the [fixture's build dependencies][audit]:

```sh
scratch=$(mktemp -d)
git fetch origin 44cd86269f54efd2f34fc014b0ca02d03bee5c31
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/census"
python3 -B tools/sqlite-pure-batch-b/replay.py "$scratch/build" "$scratch/batch-b"
```

The host step checks the unstripped final ELF SHA-256 before extraction.
It joins each local `.symtab` entry to its file-backed executable extent
using the landed leaf-bundle reader and the pinned census scanner, checks
relocation exclusion, and cross-checks the bytes and boundaries with LLVM.
The records use schema 1. Each profile has the exact fixture recipe,
digest and path, a map from symbol to binary-specific extent, body,
instruction stream, bound, validation and composed theorem, plus the alias
receipt. The pairs name the normalized evaluator and shared theorem. The host
replay requires the records to match the extracted data and exercises
rejection of changed machine bytes and changed profile metadata.

Lean checks each listed decode and execution step against the extracted
body through `Open9.step_of_listed`. Replay builds with warnings as errors,
checks the types and transitive axioms of the validations, shared proofs and
compositions, and replays their Lean modules through the kernel. Add
`--check-c-abs` to also check and replay the generated Abs bridge. That
option builds the C proof closure. ELF file decoding, SHA-256 and record comparison are
host checks. The runtime theorem is conditional on the executable mapping
and call premises above. [Theorem headers][theorems]

[audit]: https://github.com/hiloopai/silmaril-lean/tree/44cd86269f54efd2f34fc014b0ca02d03bee5c31/tools/sqlite-pure-fixture
[fixture]: https://github.com/hiloopai/silmaril-lean/pull/5510

[theorems]: ../../Silmaril/Elf/Corpus/SqliteDiagnosticB/Thms.lean
