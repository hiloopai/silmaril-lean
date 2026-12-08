# BNIL SQLite varint replay

[**The memory trace**](demo/README.md) is an interactive introduction to what the
replay checks. Download [index.html](demo/index.html) and double-click it to
watch the lesson or explore all 37 recorded cases offline.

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
