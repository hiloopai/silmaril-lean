# Automatic VEX to raw p-code

Build with the pinned toolchain using
`lake build +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Checks`.
Import Step for execution or Thms for theorems. Names below are relative to AutoVP.

* `lower` compiles arbitrary unchecked Vex.Raw.Block syntax to linear instructions.
  The operand stack groups scalar arguments. The expression proofs quantify over
  the continuation, caller and stack. Statement proofs distinguish early transfer
  from fallthrough. Block and program equality include exact errors and caller events.
* `PCode.program mode blocks` specializes the mode and allocates raw operations.
  `PCode.execute ops layout fuel pc guest caller` executes those operations.
  It never invokes the VEX expression, statement or block interpreter.
* [Thms](Thms.lean) exposes unconditional `pcode_block_correct` and
  `pcode_correct`. They equate repeated target steps with source execution
  for all syntax, modes, layouts, PCs, fuel and initial states. The earlier
  conditional interface remains available with its premise proved by
  `allocation_correct`. No certificate or per-program proof is required.
* The allocation induction relates operand groups and temporary bindings to
  immutable constants or live unique slots above the next free offset. It
  tracks canonical booleans, so a native nonzero branch implements the source
  test for one. Scalar proofs cover every accepted signature and the default
  error cases. The two multi-operation sequences (bit extraction and eager
  selection) account for repeated writes to the same fresh slot.
* `body_correct` accepts a custom linear continuation with canonical one-bit
  literals. `same_image` permits checking a reconstructed program by recompilation
  without retaining source syntax. Compare the full Lean image, including
  logical widths and fault payloads. Byte-sized wire rows alone lose information.
  `PCode.checkedInverse` runs a candidate decoder and returns a certified
  preimage only on exact equality. `inverse_correct` applies to every result.
  No decoder is bundled.

## Execution ABI

The register space uses [Guest](../Vex.lean) byte offsets and little-endian low
aliases, including lazy flag slots. It is a custom layout. Unique space is
block-local with eight-byte spacing. A one-bit value occupies one byte. Reads
snapshot registers before any later write. Both alternatives of a select execute
before the local relative CBRANCH skips a COPY. Static validation emits a trap
at the original evaluation point. Declaration checks and temporary aliases
disappear at allocation. The scalar signature probe uses evalOp on zeros only
at compile time. Its only value-dependent failures are shifts.

Code is immutable. RAM operands on direct branches denote block addresses.
Taken external branches update RIP. First matching address wins, and fuel counts
blocks including returns. RETURN 0 signals abstract caller completion after
suffix validation. It does not pop a stack. LOAD and STORE use space index 0
and [Codec memory](../../Codec/Memory.lean) including region, initialization,
little-endian access and event logging. Errors expose only the fault.
The stepper implements the emitted subset, including forward local branches.
It is not a validator for untrusted raw operations.

CALLOTHER IDs are local to this ABI.

| ID | Inputs after ID | Contract |
|---|---|---|
| 0 (trap) | none | Abort with the indexed static Fault payload. |
| 1 (check_shift) | width, count | Abort with shiftOutOfRange when count ≥ width. Otherwise no effect. |
| 2 (amd64g_calculate_condition) | condition, ccOp, dep1, dep2, ndep | evalFlags then evalCondCode, propagating their errors. Return 64-bit zero or one. ndep is evaluated but unused. |

The Lean model retains arbitrary Nat register payloads, including oversized
64-bit inputs. Arithmetic follows the source's natural-number formulas even
outside machine ranges. Physical export requires representable addresses,
indices and register values. Stock Ghidra does not supply this register layout,
fault handling, caller linkage or memory observation model.

## Ghidra export

For each block use `PCode.wire (PCode.compile mode b)`. Keep the second
component (optional fault per operation) alongside the block. Pass the first
component to `ghidra_export.materialize(factory, address, rows)` in a running
PyGhidra/JPype JVM. Use a factory with 64-bit RAM and the register, unique and
constant spaces. The adapter resolves the RAM space ID and constructs
[Ghidra PcodeOp](https://ghidra.re/ghidra_docs/api/ghidra/program/model/pcode/PcodeOp.html)
objects. It does not install an emulator or userops. Construction smoke-tested
with JPype1 1.8.1 and Maven io.joern:ghidra:10.3_PUBLIC_20230510
(SHA-256 f5381bce06f561fa9fa6360c01a943f14c74950c97d0c5d16b339974f628c290).

Calls can reuse expression and body continuations with a separate transfer ABI.
Neither Calls nor inverse translation is implemented here. Exact syntax recovery
is impossible after erasing marks, temporary names and unreachable syntax.

## Reusing scalar steps

Import Thms and use `PCode.scalar_correct l f off name operands`, where
`operands : Zip (Operand f) nodes values`. Each pair supplies the logical
width, read equality, and a bound below two for one-bit inputs. The destination
is `uniqueAt off width` with no alignment or freshness premise. Unfold
`ScalarSpec` and split on `evalOp name values`. Faults agree exactly. Success
gives the probe width, a final frame, and `ScalarOutput` with the readable
canonical result, identical guest and caller, and identical lookups at every
other unique offset. `unique_write` supplies the same postcondition for a
single write. These are offset-keyed Lean slots. Physical byte ranges still
need disjoint allocation.

`straight` threads `step` through zero-skip advances only. A control transfer
returns `.ok none`, which the scalar theorem excludes. `straight_walk` shows
how to consume either a fault or a successful frame before an arbitrary tail.
