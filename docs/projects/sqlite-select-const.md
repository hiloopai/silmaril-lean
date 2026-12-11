# SQLite constant query replay

For a worked example of stepping, reading a column and resuming, see the
[reader’s guide to the proof interfaces](sqlite-vdbe-resume.md#readers-guide-to-the-proof-interfaces).

The subject is the x86-64 SQLite 3.54.1 shared object at
`corpus/elf/sqlite/x86_64/libsqlite3.so`. Its SHA-256 is
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.
The staged source of bytes is `Libsqlite3So.F`. The five-op prepared-statement
image visits Init, Goto, Integer, ResultRow, and Halt, in that order.
[Build receipt](../../corpus/elf/sqlite/x86_64/receipt.json)

## Entry and observation

The fixture uses a prepared statement and a fresh, exclusively used in-memory
connection. It has zero cursors, no active tracing or error callbacks, and a
nonshared main B-tree with no WAL. SQLite is placed at load bias zero. The GOT
is eagerly bound to the intended SQLite and pthread symbols. The modeled ABI
caller supplies the statement, column index zero, saved registers initialized
to zero, and a return slot. Each signed `Int32` operand is encoded in the
`P1` field of the prepared `OP_Integer`. The SQL parser, statement preparation,
ELF relocation machinery, and client instructions between calls are outside
the entry contract.

NOMUTEX executes 256, 63, and 294 ordinary SQLite instructions for the three
calls. FULLMUTEX executes 260, 67, and 298 ordinary SQLite instructions,
including the two real mutex wrappers and both callback and PLT tails in
each call. The six glibc boundaries use `Prim.Std.recLock` and
`Prim.Std.recUnlock`. The model therefore schedules 262, 69, and 300 steps
for FULLMUTEX. The hardware trace on Debian glibc 2.41 recorded 335, 142, and
373 instructions, including 75 glibc instructions per call.

The scalar observation records the three return values and the prepared
statement's result-row pointer, Mem value and type tag, program counter, and
state. The x86 observation also includes the ABI return PC, post-return stack
pointer, and saved registers. The PGA action lists carry explicit read and
write footprints in the coordinates of the production structs. Call 2's
same-value x86 store to `Vdbe.rc` has no observable effect at the PGA boundary.

## Interfaces

- The instruction windows have `ElfBind.CodeAt` certificates. The five dispatch
  entries and text windows can be read in an `ElfBind.RoLoaded` image.
  [Image theorems](../../Silmaril/Elf/Corpus/SqliteSelectConst/Image/Thms.lean)
- The executable `runQuery` checks each PC and uses the existing SC x86
  scheduler. `query_sound` lifts each successful call to `MtReach`.
  [Execution theorems](../../Silmaril/Elf/Corpus/SqliteSelectConst/Execution/Thms.lean)
- `query_frames` checks the physical write footprints for all three calls.
  It also proves that Call 2 writes back the original `Vdbe.rc` value.
  `query_fixed_stores` gives the bytes of the administrative fields written
  along those paths.
  [Binary frame theorems](../../Silmaril/Elf/Corpus/SqliteSelectConst/Frame/Thms.lean)
- `production_and_scalar` uses `Vdbe.run_trace` for both programs and
  proves equality of their final VDBE state. `pga_run` lifts the local
  effects to the extracted PGA thread. `query_refines_virtual` proves
  agreement at each API return. `select_const` combines the three semantics
  for all signed `Int32` operands in both mutex modes. `select_one` specializes
  the theorem to one.
  [Protocol theorems](../../Silmaril/Elf/Corpus/SqliteSelectConst/Thms.lean)

The scoped executable regressions can be built with the theorem headers.

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteSelectConst.Thms \
  +Silmaril.Elf.Corpus.SqliteSelectConst.Checks
```
