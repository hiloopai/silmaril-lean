# Automatic call translation

The input domain is [Calls.Block](../Calls/Defs.lean), including arbitrary raw
IRSB expressions and statements and optional continuation metadata. Use
[Flat](Flat.lean) for compilation and execution. `toPCode` compiles a list
without rejecting it. `execute layout (toPCode blocks) fuel machine` counts
source blocks. Static errors become traps at their original execution point.
A taken side exit bypasses later traps, target evaluation and terminal
metadata checks. The layout, block address and IP offset are checked at
entry. Missing and duplicate addresses are diagnosed on lookup. An empty
monitor stack terminates immediately.

[Reverse](Reverse.lean) translates all existing normalized call p-code
programs into wrapped IRSBs with `toVex`. The decoder is its exact inverse on
the normalized image. Flat code has no exact syntax inverse because it
erases ABI hints, unused declarations, valid marks and other source details.

## Semantic inverse

[Graph](Graph.lean) translates flat targets with `Graph.ofFlat`.
`Graph.roundTrip blocks` composes `toPCode` with that inverse. Run the
result with `Graph.execute layout graph fuel machine`. The graph contains
new VEX expressions and statements, label edges, widths, transfer kinds
and diagnostic payloads. It retains neither the original program nor
flat opcode and varnode records.

Ordinary operations, conditional exits and local skips use the
[AutoFlat label profile](../AutoFlat/README.md). The additional effects
are a PUT to RSP and a little-endian word load into result temporary 2
followed by AutoFlat destination assignment. Computed transfers evaluate
a VEX operand and apply the same target and continuation checks.
Internal labels share block-local cells and do not consume block fuel.
This executable graph uses AutoFlat's register and scalar helpers,
Calls.loadWord, the continuation monitor, lookup and the fuel loop.
It is a model-specific VEX graph, outside the stock LibVEX IRSB format.

## Execution and export

[Defs](Defs.lean) composes AutoVP expression and single-statement chunks.
Allocation removes the operand stack, resolves temporary references and
gives each snapshot a fresh block-local unique slot. The runtime consumes
only the resulting flat list. It uses AutoVP.PCode.step on ordinary ops.
It never calls the VEX expression, statement or block interpreter.

For each addressed block, `exportBlock` returns
`((rows, faults), special)`. These are logical operands. For physical
execution use the [Calls CLI](../../../../../../tools/ghidra-varint/auto-vp/README.md#calls-profile),
which relocates guest registers and reindexes monitors after expansion.
Keep both side tables indexed by operation position. The raw operators and
varnodes use the [AutoVP ABI](../AutoVP/README.md), including its VEX guest
register offsets, scalar arithmetic, shift checks, AMD64 condition helper,
one-bit values in byte slots, local relative branches and memory space.
VEX ITE evaluates both alternatives in sequence before selecting a value.
Unknown scalar or helper signatures trap after argument evaluation.

The parallel special table distinguishes four forms.

* `rsp` exports COPY to the eight-byte guest RSP register. The explicit
  write is permitted in this profile.
* `word` exports LOAD with an eight-byte destination. Calls.loadWord
  checks the entire region before initialization and records one
  little-endian load event. Only a top-level little-endian 64-bit load
  into a declared temporary has this source behavior.
* `terminal` exports BRANCH, BRANCHIND, CALL, CALLIND or RETURN. Constant
  jump and call destinations use RAM addresses. Computed targets use
  varnodes. The runner checks the target before calling Calls.commit to
  update RIP and validate, push or pop the expected continuation. The
  monitor never performs architectural linkage. An ordinary taken
  CBRANCH updates RIP without modifying the monitor.
* `reject` exports CALLOTHER 3 with an indexed Calls.Error. AutoVP's
  CALLOTHER 0, 1 and 2 retain their original meanings.

The formal ABI uses natural numbers. Physical addresses, register values
and unique offsets must fit the chosen Ghidra address spaces. Raw rows
alone omit the monitor and diagnostic payloads. Reproducing execution
requires these tables, the stated register and memory profile, and a
driver for the helper operations. The proof concerns the Lean interpreters.
It does not validate Ghidra, the wire adapter, machine bytes or SLEIGH.

## Guarantees and replay

[Thms](Thms.lean) gives unconditional step and program equality at the
same layout, fuel and starting machine. This includes malformed programs,
the first exact fault, and the complete successful machine including all
memory bytes, events and the pending stack. Neither interpreter exposes
partial effects on failure. The proof composes the frontend with a slot
invariant and AutoVP.PCode.scalar_correct. `normalized_correct` transports
the independent normalized runner through both translations.
`same_image` gives execution equality for any two preimages. `graph_step` and
`graph_correct` cover all flat targets. `roundTrip_correct` gives exact
execution equality from arbitrary Calls.Block programs through flat p-code
to the graph, with no source recovery or per-program obligations.

[Checks](../../../../../Proofs/Machine/Ghidra/Varint/VexGhidra/AutoCalls/Checks.lean)
runs both the flat interpreter and the reconstructed graph directly.
It proves a mixed nested execution on both, a helper fault and a collision
caused by erasing an ABI hint. It prints axiom dependencies for every
public theorem and all four regression proofs.

Build and replay from the repository root with the pinned toolchain.

```sh
lake build +Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Checks
lake env leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Checks
```
