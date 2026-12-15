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

## Execution and export

[Defs](Defs.lean) composes AutoVP expression and single-statement chunks.
Allocation removes the operand stack, resolves temporary references and
gives each snapshot a fresh block-local unique slot. The runtime consumes
only the resulting flat list. It uses AutoVP.PCode.step on ordinary ops.
It never calls the VEX expression, statement or block interpreter.

For each addressed block, `exportBlock` returns
`((rows, faults), special)`. Feed the rows to the
[AutoVP Ghidra adapter](../AutoVP/ghidra_export.py) with the block address.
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
