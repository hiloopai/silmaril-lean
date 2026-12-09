# BNIL SQLite varint replay

From the repository root, run:

```sh
./tools/bnil-varint/replay.sh
```

The command checks the archived ELF and Binary Ninja snapshot, builds and
checks the Lean modules, generates a Sail program and the VeIR inputs for
each lift tier, and runs the compiled Sail binaries and VeIR. It compares
normal completion, the decoded word, encoder/decoder/length returns, the
encoded bytes, write bounds and every ordered memory event. An independent
format calculation checks the encoded bytes and length contract. The
comparator's negative checks test decoded value, byte count, write bounds,
and reordering or dropping an event in the scratch buffer.

The isolated Lake package uses the repository toolchain and its BNIL sources
with core Lean libraries. Replay requires Elan, Python 3.10+, GCC, GMP and
zlib development libraries, Sail 0.20.0 with `z3` on PATH, and the pinned
`veir-interpret`. The command looks for `SAIL_BIN` or `VEIR_BIN` first,
then the usual `/tmp/sail-tool` and `/tmp/veir-tools` installations, then
PATH. With Elan, Nix and Git installed, `--bootstrap` fetches missing backend
tools from the pins below. Set `BNIL_JOBS` to adjust VeIR parallelism or
`BNIL_ARTIFACT_DIR` to an existing directory to retain the generated sources,
reference JSON and raw results. [Fixture and tool pins](fixtures/PROVENANCE.md)

## Library and replay harness

`Silmaril/Machine/BNIL/` provides the IR, interpreter, and emitters for any
program in the executable profile. `MemoryLayout` declares an ordered list of
disjoint regions. `runInvocations` threads memory through a list of scalar
calls and records a caller-supplied 64-bit tag with each memory event.
`Sail.emitProgram` emits the runtime and translated functions for reuse in a
custom entry point. `Sail.emit` and `VeIR.emit` run invocation lists and report
returns, initialized-byte snapshots, and ordered memory events.

`tools/bnil-varint/Varint.lean` supplies the fixture's regions, ABI, test
inputs, and observation rules. The replay comparator reconstructs the codec
observations from the generic backend output, checks that the encoded bytes
and decoded word are initialized, and derives write footprints from the trace.

## Checked Binary Ninja frontend

Run `./tools/bnil-varint/ninja/check.sh` to check the three exported tiers
against the actual importer and build the proof from finite source executions
through both targets. The [frontend contract](ninja/README.md) lists the
supported operands, ABI and exporter assumptions, and mutation tests.

## Joint translation soundness

[TranslationSound.lean](../../Silmaril/Proofs/Machine/BNIL/TranslationSound.lean)
connects the [Sail proof](#sail-proof-and-replay) to the
[VeIR simulation](veir/README.md) for arbitrary invocation lists on the
profile accepted by `VeIR.lower p layout calls cap = .ok m`. The execution theorems
require target fuel at least `VeIR.fuelBound m calls sourceFuel`.
The source budget applies separately to each top-level Sail invocation.

| Theorem in `Silmaril.Machine.BNIL.TranslationSound` | Guarantee |
| --- | --- |
| `veir_of_sail_ok` | If a fresh compiled Sail run succeeds and its actual trace fits `cap`, executing and decoding `m` returns a clear trap flag, the same returns, region-ordered optional bytes and chronological events. |
| `veir_of_sail_trap` | A semantic Sail error gives a decodable wire with its trap flag set, assuming `calls.length * sourceFuel ≤ cap`. The other fields are unspecified. |
| `sail_checked_iff` | Successful lowering supplies the source, layout and call checks. Checked Sail emission of that trial succeeds exactly when the flat size is below 2^31. |
| `translation_sound` | Under the static capacity bound and excluding BNIL instruction exhaustion, `Agree` relates the singleton `SailIR.execTrials` result directly to `VeIRCore.exec m fuel >>= VeIRCore.decodeWire layout calls cap`. Neither target outcome is assumed. |

The joint theorem identifies both printer inputs. The Sail C vector limit
only guards checked text emission. The executable agreement still applies to
larger accepted layouts. Serialization, parsing, external interpreters and
native code generation remain outside the Lean proof.

From the repository root, build both proofs together and inspect the bridge's
axioms. The replays below use the prerequisites and pins listed above.
The VeIR bootstrap installs the pinned checkout under `/tmp/veir-tools` by
default so the unified driver can reuse its interpreter.

```sh
lake build --wfail +Silmaril.Machine.BNIL.VeIR.Thms \
  +Silmaril.Proofs.Machine.BNIL.SailSound +Silmaril.Proofs.Machine.BNIL.TranslationSound
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Proofs.Machine.BNIL.TranslationSound
open Silmaril.Machine.BNIL.TranslationSound
#print axioms veir_of_sail_ok
#print axioms veir_of_sail_trap
#print axioms sail_checked_iff
#print axioms translation_sound
LEAN
./tools/bnil-varint/replay-sail.sh
./tools/bnil-varint/veir/replay.sh --bootstrap
./tools/bnil-varint/replay.sh
```

## Sail proof and replay

[The proof](../../Silmaril/Proofs/Machine/BNIL/SailSound.lean) relates
`runInvocations` to [executable SailIR](../../Silmaril/Machine/BNIL/SailIR.lean)
on the output of [`Sail.compile`](../../Silmaril/Machine/BNIL/Sail.lean).
In `Silmaril.Machine.BNIL.SailSound` the main results are

- `snapshot_eq` proves `s.snapshot.toList = expectedSnapshot l m` for a valid
  layout and related memory. The reference is defined solely in terms of BNIL
  as `l.regions.flatMap fun r => (List.range r.size).map fun i => m[r.base + i.toUInt64]?`.
  This preserves region order, written zeros and every unwritten byte.
- `sail_trial_equiv` uses `empty_state_sound` to start with an empty map, two
  fresh flat arrays and empty traces. For every program, layout, invocation
  list and fuel, mapping both results to observations gives equal `Except`
  values. `sail_trial_success` gives a target run with identical returns,
  chronological events and exact snapshot. `sail_trial_trap_iff` gives both
  directions for every error string, including fuel exhaustion.
- `sail_trials_equiv` lifts this equality to `SailIR.execTrials`, which resets
  between trials and stops on the first failure. `sail_default_trial` connects
  the default single-trial rendering and execution to the 100000-step budget.
  Each top-level call gets that budget afresh. Its callees share it. Statements
  and terminators cost one tick each, and phi copies are free.
- `emitChecked_iff` characterizes successful checked emission. The program
  must validate, the layout must be valid with fewer than 2^31 flat slots,
  and every harness call must match an existing compiled function's arity.
  `sail_emit_sound` identifies the emitted program prefix as
  `Sail.renderProgram (Sail.compile p) layout fuel`, followed by the harness
  for those trials, and gives the execution equality for that same AST.

The replay driver uses `Sail.emitChecked`. The lower-level `Sail.emit` and
`Sail.emitProgram` assume their inputs have been checked. Sail 0.20's generated
C uses signed 32-bit vector indices and initialization counters. The checked
size bound covers total storage, independently of the base addresses.
The Lean equalities have no such bound. Sail streams events without a fixed
event count limit. Actual execution needs enough memory and stack. Direct
self-tail calls restart the CFG loop after capturing arguments and resetting
locals. Other calls, including mutual tail calls, can consume native stack.

Lean proves the AST results and the choice of AST supplied to the renderer.
The text encoding, Sail parser, compiler, C runtime and native execution are
tested externally. On failure the Lean results carry only an error string.
Native assertions report a category and exit with status 1. Already printed
events can precede an assertion, with no completed row for the failed trial.

From the repository root, check the proof and audit its public declarations
with the pinned Lean toolchain.

```sh
make check CHECK_TARGETS='+Silmaril.Machine.BNIL.SailIR +Silmaril.Machine.BNIL.Sail +Silmaril.Proofs.Machine.BNIL.SailSound'
{
  printf 'module\nimport Silmaril.Proofs.Machine.BNIL.SailSound\nopen Silmaril.Machine.BNIL\n'
  sed -nE 's/^theorem ([^ ]+) .*/#print axioms Proofs.\1/p' Silmaril/Proofs/Machine/BNIL/Core.lean
  sed -nE 's/^theorem ([^ ]+) .*/#print axioms SailSound.\1/p' Silmaril/Proofs/Machine/BNIL/SailSound.lean
} | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```

Run `./tools/bnil-varint/replay-sail.sh` with Sail 0.20.0, Z3, GCC, GMP,
zlib and GNU coreutils available. This Sail-only check accepts `SAIL_BIN`,
`CC` and `BNIL_ARTIFACT_DIR`. It compares BNIL and SailIR, then compiles
the emitted Sail and checks stdout, stderr and exit status. It covers all
three lift tiers, empty layouts and trials, calls and simultaneous phis,
widths 1 through 8 at the top of the address space, reset after 65 events,
exact and insufficient budgets, and trapping paths.

## Executed profile

The BNIL program contains sized scalar expressions and instructions, byte
memory effects, blocks, predecessor phis and calls. A single Lean interpreter
executes the program for every tier. The importers read the three independently
exported forms. The LLIL adapter lowers each x86 register slice and writes a
32-bit result as a zero-extended backing word. The SSA adapters check scalar
phi edge coverage and propagate current memory version labels over every
reachable CFG edge before replacing memory versions with explicit effects.
Both import paths reject opcodes from the other tier family. Scalar header
phis capture all selected values and their initialization states before
updating any destination.
Each load embedded in the exported expression is emitted as a separate effect
in operand evaluation order.

The invocation adapter establishes the synthetic SysV argument positions,
buffer `[0x1000, 0x1009)`, result `[0x2000, 0x2008)` and scratch
`[0x3ff6, 0x4000)`. The tail transfer preserves the frame parameter and byte
memory. The observation includes explicit codec data loads and stores,
including accesses to the scratch array. Instruction fetch and the implicit
return-address pop fall outside the observation. The replay corpus contains
only valid, initialized reads. Lean, Sail and VeIR each reject reads of
unwritten bytes, including multi-byte loads that cross an unwritten byte.
Each call starts with fresh local initialization state. Parameters and
assignments establish defined values, and a phi copies the selected value
together with its definedness. Reading an undefined local in an expression
traps in each backend.

For each of the first eight encoded lengths, replay uses the minimum,
midpoint, and maximum. For nine-byte encodings it uses:

```text
0100000000000000 0100000000000001 0102030405060708
7ffffffffffffffe 7fffffffffffffff 8000000000000000
8000000000000001 ff00000000000000 fffffffffffffffe ffffffffffffffff
```

The 34 public-entry cases are supplemented by direct `putVarint64` cases
at `0x4000`, `0x00ffffffffffffff`, and `0x8000000000000000`.
The encoder makes eight scratch accesses at length three and adds two
scratch accesses for each further length through eight. Lengths one, two and
nine have no scratch accesses. At `2^63-1` the counts are `9/9/9`. At
`2^63` they are `9/9/10`. The full checked trace can contain up to 35
events for the selected cases.

## Backend boundaries

Sail emits a function per imported function, with a CFG loop and simultaneous
edge phis. The native binary writes CSV records via the C runtime
`print_endline` binding. Each trial starts with fresh memory and emits
`event,<tag>,<op>,<addr>,<width>,<value>` rows, followed by
`trial,<index>,<return>...` and `mem,<index>,<byte>...` rows. An uninitialized
byte appears as `-` in the snapshot. An out-of-bounds access or undefined read
fails a Sail assertion.

VeIR uses allocation-backed LLVM pointers for the buffers and logs the
synthetic address separately. Its shared memory loop checks the entire access
against each region, uses alignment 1, and assembles and scatters bytes in the
stated byte order. It returns a trap flag, one return value per invocation,
a byte snapshot, the trace length, and a fixed-capacity trace (48 events by
default). Both backends order snapshot bytes by declared region, then by
increasing address. In the VeIR snapshot, `256` denotes an uninitialized byte.
Each trace event holds a header, a full 64-bit address and a full 64-bit
payload. The header packs the invocation index, operation, and width. The
index resolves to the invocation's original 64-bit tag. The comparator
requires the exact `Program output: #[...]` format with i64 values and
rejects undefined behavior even when the CLI reports exit status zero.

The pinned default VeIR interpreter executes the LLVM CFG and memory
operations and lacks execution support for both `llvm.call` and
`func.call`. The projection expands acyclic calls and tail transfers into
one entry function. Each expanded activation has its own slots. The
`--ctree` interpreter supports real calls, but earlier smoke tests at this
pin hit a 75-second limit on a much smaller memory trace than the full codec.
The full-suite replay uses the default mode. The replay is a finite
differential test of the supplied lift, with no independent x86 instruction
decoder or ISA validation.
