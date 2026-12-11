# SQLite varint length from Ghidra p-code to Sail and VeIR

Both backends execute a graph lowered from the
[SQLite 3.50.4 length fixture](../README.md). The input to lowering is
the complete list of raw SLEIGH p-code operations in
[Fixture.lean](../../../Silmaril/Machine/Ghidra/Varint/Fixture.lean).
The result counts seven-bit groups. Zero takes one group and words with
bit 63 set take ten. SQLite's wire format uses at most nine bytes.

## ISA soundness

ISA soundness would require agreement with **independent execution in
Sail's x86 formalization**. That model must fetch and decode instructions
from the same [fixed code bytes](../length.hex) used for the p-code lift.
Under the Harvard architecture assumption, code is immutable and data
memory is separate and mutable. Data writes cannot change any byte
fetched as an instruction, so self-modifying code is excluded.

The [Sail emitter](sail/emit.py) generates a program from the lowered
p-code graph. It never invokes the x86 model to execute the fixture bytes.
Agreement with that program, VeIR, another lift or the SQLite count
specification does not establish ISA soundness. The proofs below start
at the p-code snapshot.

## Run from the repository root

For the offline proofs, diagnostics and test inputs, install
[the pinned Lean toolchain](../../../lean-toolchain), Python 3.10+ and
`sha256sum`. The [local Lake project](lakefile.toml) builds the needed
Silmaril modules without fetching packages.

```sh
./tools/ghidra-varint/backends/check.py --lean-only
```

For both external runs and their proof checks, use Linux with elan, Git,
Bash, curl, tar, GNU coreutils, a C toolchain, pkg-config and development
headers for GMP and zlib. The first run downloads the pinned public tools
into the user cache. The root Lake dependencies and toolchain stay unchanged.

```sh
./tools/ghidra-varint/backends/check.py --out /tmp/ghidra-length
```

Choose a new output directory or omit `--out` for temporary files. For each
suite, inspect `<suite>.json` for the CFG and inputs, `<suite>/` for the exact
Sail and MLIR files used, and `<suite>.{expected,sail,veir}.jsonl` for the
three executions. The external tools receive no expected outputs.
For independent commands, version pins and proof details, see
[Sail](sail/README.md) and [VeIR](veir/README.md).

The root library check is `lake build --wfail +Silmaril.Machine.Ghidra.Backends.Checks`.
External replay is opt-in.

## Lowering and observations

[The checker](../../../Silmaril/Machine/Ghidra/Backends/Defs.lean) requires
contiguous, positive instruction spans starting at zero. It checks widths,
operand spaces, aligned temporary definitions local to each instruction,
branch position and every successor. Errors identify a bad span, an invalid
operand or operation by PC and zero-based index, or a dangling edge. This
includes unreachable instructions. Only the complete one-byte linkage
packet is treated as return. All other loads and returns are rejected.

The 10 markers yield 10 blocks with 90 scalar assignments, two conditional
branches and two returns. Each return abstracts three linkage operations.
The other six blocks end in explicit jumps. The checked graph retains flag
writes and padding. EAX is the low 32 bits of RAX. A low write preserves the
upper half until a separate zero extension clears it. In this profile
`BOOL_NEGATE` flips bit zero, even for noncanonical flag bytes.

[Cases.lean](Cases.lean) obtains the reference trace from raw p-code
steps and compares its result with `Varint.execute`. A trace row contains
the executed PC followed by the **post-state** in RDI, RAX, CF, OF, SF, PF,
ZF order. Fuel counts IMARKs, including return. Exhaustion keeps the
completed prefix. [The replay check](check.py) compares status and every
field of every row, including the return value in the last successful row.

| Suite | Cases | Completed IMARKs | RAX at return for 16384 |
| --- | ---: | ---: | ---: |
| Original length | 48 | 705 | 3 |
| Shift by eight at PC 19 | 6 | 89 | 2 |
| Redirect the back edge at PC 23 to PC 32 | 6 | 44 | 2 |
| Replace zero extension at PC 16 with an EAX shift by 2³² | 7 | 102 | 0 |

The original inputs include both sides of all nine count transitions, every
starting PC, carry and signed overflow, arbitrary flag bytes and three
exhausted runs. The last edit also checks that the full shift count survives
narrowing and that a nonzero upper half of RAX survives a low write.
[Negative checks](../../../Silmaril/Machine/Ghidra/Backends/Checks.lean)
require specific diagnostics for malformed p-code. Sail must reject a
narrowed register declaration and VeIR a missing terminator.

## What is proved

| Model | Guarantee and assumptions |
| --- | --- |
| [Silmaril CFG](../../../Silmaril/Machine/Ghidra/Backends/Thms.lean) | For any successful lowering, representable initial registers, PC and fuel, `trace_eq` preserves the raw trace and result, including errors. `source_result` connects the trace to the original interpreter. `lower_length` certifies the snapshot. `finished` and `length_eq` give the count at entry and preserve the opaque caller. |
| [Sail-generated Lean](sail/Check.lean.in) | For the original graph, the actual generated dispatcher preserves control flow, RDI, RAX and ZF. A Lean loop with explicit fuel terminates from entry with the correct count for all inputs and at least 32 steps. The shift edit has a [proved counterexample](sail/Shift.lean.in). |
| [VeIR interpreter](veir/Sound.lean) | The [length certificate](veir/Length/README.md) derives per-block agreement and valid entry for any verified context matching the reified graph. It proves full trace agreement, termination within 32 steps, unchanged memory and the count for every `UInt64` through upstream `interpretFunction`. The certificate has a separate check. |

The [scalar proofs](../../../Silmaril/Machine/Ghidra/Backends/Scalar/Thms.lean)
use Silmaril's [Sail bitvector dialect](../../../Silmaril/SSA/Sail/Defs.lean)
and Lean bitvectors. Each proof check audits transitive axioms against
`propext`, `Classical.choice` and `Quot.sound`. External trace comparisons
exercise serialization, emitters, toolchains and runtimes on the listed
inputs. The proofs assume valid return linkage and start at the raw snapshot.
They do not establish fidelity of compilation or SLEIGH translation.

[Blocks and the fuelled trace loop](../../../Silmaril/Machine/Ghidra/Backends/CFG.lean)
are parameterized by the actions, operands, error and state types. A profile
with data memory can carry bytes and ordered read/write events in the state
and report its own first fault. The length backends have no data loads or
stores and do not execute varint put or get.
