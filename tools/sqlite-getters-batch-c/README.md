# SQLite 3.54.1 getter receipts

The matched stock `-O2` GCC and Clang builds supply four public functions.
The `-fno-inline` diagnostics supply the retained, internal pager function.
The row addresses are ELF virtual addresses at zero load bias. Each theorem
uses an arbitrary common load bias and the exact bytes of its complete static
symbol extent.

| Symbol | GCC entry | Clang entry | Result and pre-return data access |
| --- | --- | --- | --- |
| `sqlite3_db_handle` | `0x27450` | `0x1aad0` | Null returns null. Otherwise read the eight-byte `Vdbe.db` field at RDI. |
| `sqlite3_str_errcode` | `0x25bd0` | `0x11090` | Null returns `SQLITE_NOMEM` (7). Otherwise read the unsigned `sqlite3_str.accError` byte at RDI + 28 and zero-extend to RAX. |
| `sqlite3PagerBackupPtr` | `0x105b0` | `0x12b20` | Form the address of `Pager.pBackup` at RDI + 112. The LEA does no data read. |
| `sqlite3_sourceid` | `0x29450` | `0x2a800` | Form the address of the pinned NUL-terminated source ID string in the same image. The LEA does no data read. |
| `sqlite3_libversion` | `0x280a0` | `0x21b40` | Read one eight-byte GOT slot and return the locally resolved address of the pinned `3.54.1` NUL-terminated string. |

The two guarded getters share their respective field and null-path contracts.
On a non-null path the caller supplies a live object of the named C type for
source-level use, and the machine theorem requires a nonwrapping
lower-canonical readable field span with backing bytes. The pointer result of
`sqlite3_db_handle` is an opaque 64-bit value. The proof requires no access to
its pointee. The pager theorem requires a non-null lower-canonical member
span. A C caller supplies a live, correctly laid out `Pager` and member
provenance. It need not read the value of `pBackup`. The machine theorem
permits aliasing between the data, return slot, code, and other objects when
the simultaneous byte and permission premises hold. C object and pointer
lifetime rules remain caller obligations.

`sqlite3_sourceid` requires the exact source ID bytes readable at the
RIP-derived image address. The replay checks the file-backed read-only
`PT_LOAD` slice and excludes overlapping dynamic relocation writes.
`sqlite3_libversion` additionally requires the exact `R_X86_64_GLOB_DAT`
relocation with zero addend for the defined dynamic symbol `sqlite3_version`.
Replay checks the addressed slot in the file-backed read/write `PT_LOAD` and
`PT_GNU_RELRO` span, the dynamic symbol definition and the exact bytes of its
read-only string. At runtime the loader must have put this image's string
address in the slot, and both the slot and the string must be backed and
readable when called. Symbol preemption, interposition and a loader that
resolves outside this image are outside this contract. The loader and the
source-level C object model are premises at this boundary.

Every contract requires a SysV AMD64 entry (`RSP ≡ 8 mod 16`), the exact
executable bytes at a nonwrapping lower-canonical entry, and a backed,
readable eight-byte return slot holding a lower-canonical exit address.
The stack advance stays in the lower-canonical range. The proofs end at the
first RET, with the precise data read trace including the RET load. They give
an exact final machine state, with RIP and RSP updated for RET, the value in
RAX, all other modeled GPRs and FS base preserved, and the complete modeled
memory preserved. Flags are preserved on the LEA and GOT bodies. The
guarded paths expose the modeled TEST flags, except the db-handle null path
exposes the modeled XOR flags. This includes an undefined adjust flag where
appropriate. Execution is sequential with no concurrent changes. Run proofs
are over the existing `X86.Ext` semantics and `Process.Memory` model.

## Strict replay

From the repository root, with the Lean toolchain in `lean-toolchain` and the
compilers, headers, binutils, and LLVM tools in the fixture documentation:

```sh
scratch=$(mktemp -d)
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/census"
python3 -B tools/sqlite-getters-batch-c/replay.py "$scratch/build" "$scratch/batch-c"
```

[Build fixture](../sqlite-pure-fixture/README.md) ·
[Audit commit](https://github.com/hiloopai/silmaril-lean/commit/44cd86269f54efd2f34fc014b0ca02d03bee5c31) ·
[Fixture PR](https://github.com/hiloopai/silmaril-lean/pull/5510)

[`records.json`](records.json) uses schema `sqlite-getters-batch-c/v1`. Each
row contains the profile, symbol, SysV ABI, entry offset, final ELF SHA-256,
static symbol table and index, mapped section and file/virtual extent, body
bytes and digest, shared contract ID, normalized instruction stream, and Lean
theorem name. Image-backed rows include the exact image data and binding
evidence. Replay derives the rows from the independently pinned ELFs using
the existing census and ELF readers, checks extent and relocation coherence,
and checks GNU and LLVM instruction boundaries. It compares the entire
record to the observed values, including the profile. The negative checks
exercise a changed body receipt, changed profile receipt, changed ELF byte,
a changed relocation addend, and a stock compiler profile swap.

Replay emits the concrete Lean certificate, checks its axiom dependencies,
and replays the new modules and certificate with the existing LeanChecker
entry point. The host verifies SHA-256 and ELF metadata. Lean checks the
decoded executable paths and the runtime contracts for those exact bytes and
placement constants. `checked-records.json` is written only after the host
checks and kernel replay succeed. `streams.json` records the comparison
across all ten fixture profiles. Each of the five names has one instruction
stream after ignoring padding, normalized branch distances and RIP-relative
displacements. This gives ten binary-specific receipts and zero credit for
reuse across different instruction streams.

[Contract definitions](../../Silmaril/X86/SqliteGetters/Defs.lean) ·
[Theorem header](../../Silmaril/X86/SqliteGetters/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/X86/SqliteGetters/Sound.lean)
