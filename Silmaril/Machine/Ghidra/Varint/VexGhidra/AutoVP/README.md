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
  error cases. The multi-operation sequences (bit extraction, 64-bit complement and eager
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

Use the [hosted CLI](../../../../../../tools/ghidra-varint/auto-vp/README.md#raw-p-code-and-host-contract).
`PCode.wire` describes logical offsets. Never place these directly in
Ghidra register space. For example, VEX offset 16 denotes RAX and would
alias RDX in the Ghidra x86 language.

The [relocator](../../../../../../tools/ghidra-varint/auto-vp/lower.py)
uses `x86:LE:64:default` and stores guest slots in persistent unique
space at the following byte offsets.

| Guest slots in order | Offsets |
| --- | --- |
| RAX, RCX, RDX, RSP, RSI, RDI, R8, R9 | 16, 24, 32, 48, 64, 72, 80, 88 |
| ccOp, ccDep1, ccDep2, ccNdep, RIP | 144, 152, 160, 168, 184 |

Logical unique offset u maps to byte offset 256 + 2u. The intervening
eight-byte slots hold expansion scratch. One-bit values occupy one byte.
The adapter resolves the RAM space ID and expands logical userops 1 and
2. The remaining fault userop uses the first index after the language's
userops and the block-local diagnostic table. The host handles lookup,
fuel, RIP transfers, abstract return and checked memory events. The CLI
compares Ghidra and both Lean executions per run.

## Reverse translation and calls

[AutoFlat.roundTrip_correct](../AutoFlat/Thms.lean) proves semantic
recovery in the VEX label-graph executor. Marks, temporary names and
unreachable syntax can be erased. Exact preimage checking and the
[Codec-specific inverse](../AutoPV/README.md#choosing-a-reverse-path)
are separate interfaces. Neither is required for general base lowering.
[Calls](../Calls/README.md) uses explicit continuations and checked
linkage. [AutoCalls](../AutoCalls/README.md) implements this separate
profile. Select it in the [CLI](../../../../../../tools/ghidra-varint/auto-vp/README.md#calls-profile)
with an expected stack or live `--calls`.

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
