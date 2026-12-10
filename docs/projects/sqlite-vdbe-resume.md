# Resuming a saved SQLite statement

## Reader’s guide to the proof interfaces

Imagine calling `sqlite3_step` three times on the same prepared statement.
The first two calls return the status ROW. The integer is in column zero.

| Call | What just came back | What’s left to run |
| --- | --- | --- |
| 1 | ROW with 42 | Produce 7, then finish |
| 2 | ROW with 7 | Finish |
| 3 | DONE | Nothing more in this run |

Think of the right column as a **delimited continuation**. Each return
hands control back to the caller. The statement and its environment hold
what the next call needs. The caller enters SQLite afresh each time. No native stack is captured.
Seeing 42 alone tells you nothing about the next integer.

### Which proof do I use?

- **Follow the bytecode.** SQLite’s bytecode interpreter is called the VDBE.
  Given a run to the next row or halt (`Next`), the
  [bytecode theorems](../../Silmaril/Formats/Sqlite/Vdbe/Boundary/Thms.lean)
  tell you how the row history and halt status change (`next_effect`) and
  give you the underlying instruction steps (`next_trace`).
- **Start at the beginning.** Give
  [Resume.complete](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Thms.lean)
  any database, `some 42` and `7`. Both the bytecode interpreter and the
  model executing SQLite 3.54.1’s x86-64 instructions produce the sequence
  above. Use `none` in place of `some 42` for just 7, then DONE.
- **Continue from a pause.** Show that both states satisfy the
  [conditions for the same phase](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Defs.lean)
  and the interpreter hasn’t halted. That shared phase makes them *related*.
  [Resume.resume](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Thms.lean)
  gives you the same next event on both sides and related states again.
  After 42, apply it once to get 7 and again to get DONE.
- **Read a column before continuing.** After the last row, give
  [column_preserves](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Thms.lean)
  the native memory and process conditions called `Saved`.
  `sqlite3_column_int(stmt, 0)` returns 7 and leaves those conditions
  intact, so `finish` still gives DONE. This proof doesn’t cover reading
  42 before the second row or preserve the full relation. At a pause,
  `machineInv` also requires the previous step’s return record. The column
  call has its own return value. Separating that record from the conditions
  for continuing is a proposed change.
- **Compare what a client sees.** For one integer and either mutex mode,
  [query_refines_virtual](../../Silmaril/Elf/Corpus/SqliteSelectConst/Thms.lean)
  compares the native run with a handwritten sequence of memory actions
  (the Maurer/PGA model). The SQLite return values and observed statement
  fields agree after step, column read and step. This comparison says
  nothing about intermediate instructions or how to resume another query.

The [general resumption rule](#reusing-the-theorem) requires a proof for
each machine at each phase. Here those proofs cover two prepared programs
on an exclusively used connection without a connection mutex (NOMUTEX).
The [single-row query proof](sqlite-select-const.md) also models locking
in FULLMUTEX. `Resume.observe_query` reuses individual call proofs for
the single-row NOMUTEX client. The older proof still replays the whole
query even in NOMUTEX. See [what still gets replayed](#remaining-replay-and-checks).

## Proved programs

`complete db a b` starts both machines from their entries, with no simulation
premises. The database is arbitrary and neither program reads a table.
Each immediate is an independently quantified signed `Int32`.

| Input | Opcode slots visited in successive calls | Events |
| --- | --- | --- |
| `a = none` | 0, 4, 1, 2 / 3 | row b, DONE |
| `a = some k` | 0, 4, 5 / 6, 1, 2 / 3 | row k, row b, DONE |

The first program uses the original prepared image. The second is a constructed
seven-op statement. Its slot 6 jumps to the existing Integer, ResultRow, Halt
block. The proof starts after preparation and makes no claim about which SQL
text the parser would compile to this layout.

[Native definitions](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Defs.lean)
give `native` only the input configuration. It runs thread 0 to its **first**
return to the caller, with up to 294 scheduler steps. It decodes 100 with
the integer Mem tag and row address as a singleton row and 101 as Halt 0.
Each verified path checks the full ABI and statement observation.
`native_sound` gives `MtReach` for each such edge. `code_covered` ties the
two spliced PC lists to the same [ELF windows](../../Silmaril/Elf/Corpus/SqliteSelectConst/Image/Thms.lean).
The scheduler is deterministic here. Reachability is an existence statement
in the SC relation, with caller re-entry between calls.

## What the invariant buys

`observation_insufficient k` gives two reachable first returns with equal
`observeCall` records, including all six SQLite fields. Their next integers
are 0 and 1. The dormant immediate in slot 1 differs.

`Saved b more k steps c` inspects only the input. It requires a live process,
the fixture mappings, equality of the byte maps filtered by `fixed`, and
the byte reads listed in `fields`. The fixed part includes the code, bindings,
connection layout, shared bytecode including immediate b, and caller return
slot. It excludes the old scratch stack, the row-call store spans, the opcode
count and slots 4 through 6. The field reads constrain the relevant mutable
storage, including the result cell, active count, statement PC and state.
Before a second row they also fix the cache counter and the jump in slot 6.
This is a sufficient, deliberately strong frame condition.

- `next_row` works on any such saved state at slot 6 with VM step count 3.
  It produces b and establishes the slot 3 invariant with count 6.
- `finish` works at slot 3 for arbitrary old cell k, earlier immediate b
  and low 32 bits of the VM step counter. It returns DONE and checks the
  terminal observation. The terminal relation imposes no further stepping
  obligation.
- `column_preserves` reads column zero at slot 3 and preserves `Saved`.
  `Resume.observe_query` composes this with the single-row entry and the
  shared Halt suffix to recover the original three-call NOMUTEX observation.

The [memory lemmas](../../Silmaril/Proofs/Elf/Corpus/SqliteSelectConst/Resume/Memory.lean)
show that reinstalling matching fields is the identity and that reads of
fixed bytes agree with the reference. Unconstrained bytes stay symbolic.
The local proofs take no trace or future result as an input. The entry
contracts establish the invariant on actual returned states.

## Reusing the theorem

The generic [definitions](../../Silmaril/Formats/Sqlite/Vdbe/Boundary/Defs.lean)
and [theorems](../../Silmaril/Formats/Sqlite/Vdbe/Boundary/Thms.lean) apply
to any program and database. `Next` takes zero or more silent VDBE steps
and exactly one ResultRow or Halt. `next_unique`, `next_effect` and
`next_trace` establish determinism, the change to the row log and halt
status, and a trace in the instruction semantics. `walk_trace` joins these
traces across successive returns.

To instantiate `Simulation`, choose labels for the remaining computation
and a partial function giving the event and successor label. Prove that an
active abstract invariant enables a label transition. Independently for
each machine, show that one enabled label transition executes and
establishes the successor invariant. `Related` means sharing a label.
`resume` gives progress, `agree` covers any two returned successors,
and `from_native` and `from_vdbe` transfer finite event sequences in
either direction. `lift_walk` builds a run from a path in the label graph.
A walk can stop after any row and ends on Halt. The graph can contain cycles.

These are conditional results for other programs. The
[concrete instance](../../Silmaril/Proofs/Elf/Corpus/SqliteSelectConst/Resume/Protocol.lean)
discharges the obligations at ready, first row, last row and done.
No general native contract for cursors, callbacks, concurrent clients,
errors, reset after DONE or FULLMUTEX is supplied.

## Remaining replay and checks

Five local proofs still use kernel-checked symbolic evaluation of the
scheduler. The single-row entry costs 256 steps, the two-row entry 232,
the second row 210, column access 63 and Halt 294. The same Halt lemma serves
both programs and the column client. The [return proof](../../Silmaril/Proofs/Elf/Corpus/SqliteSelectConst/Resume/Return.lean)
checks that the PC lists fit the bound and never visit the caller internally.
The protocol proofs reuse these lemmas without evaluating the concatenated
calls. Local proof terms can still be large.

The new header imports neither the original binary observation proofs nor
the three-call frame proofs. It reuses the single-step scheduler soundness,
PC coverage and byte/word encoding lemmas. The imported `Values` module
also builds a PGA observation proof, but the continuation proofs do not
use that theorem. The original two-mode theorem and frame checks keep
their original whole-query replay dependencies.

```sh
make check CHECK_TARGETS="+Silmaril.Formats.Sqlite.Vdbe.Boundary.Thms \
  +Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Thms \
  +Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Checks"
```

[Executable checks](../../Silmaril/Elf/Corpus/SqliteSelectConst/Resume/Checks.lean)
exercise signed extremes, equal consecutive rows, insufficient fuel and
overwriting scratch between calls.

To inspect the transitive axioms of the main results, compile the following
with `lake env lean`.

```lean
module
import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Thms

open Silmaril.Elf.Corpus.SqliteSelectConst
#print axioms Resume.resume
#print axioms Resume.complete
#print axioms Resume.observation_insufficient
#print axioms Resume.observe_query
#print axioms Resume.native_sound
```
