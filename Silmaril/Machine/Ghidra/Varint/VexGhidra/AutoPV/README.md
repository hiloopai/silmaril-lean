# Automatic codec translation

Import AutoPV.Thms for the exact profile and AutoPV.Native for export.
Build the tests with
`lake build +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Tests`
using the repository toolchain. Only Lean core and the local Codec.Memory,
Codec.PCode, Codec.Run and Vex modules are runtime dependencies.

## Exact profile

Map compile over the input list. The program theorem equates the full Except
result for every layout, fuel, entry, register file and caller state. First
matching address wins. Each block consumes one instruction of fuel and starts
with fresh scratch and temporary bindings. Successful memory accesses retain
the event prefix and order. Except discards state on failure in both models.

Body is an extended intermediate representation. Each binding pushes a Nat
onto an immutable temporary stack. Width annotations guide export. The exact
machine needs unrestricted naturals because even full registers and flags can
be initialized above their nominal widths. It shares these primitives:

* Codec.Scratch.read/write for individual checked constants, register slices,
  flags and unique-space cells. Four-byte writes retain the upper half.
* Unary/Binary.widths at compile time and Unary/Binary.eval on scalar values.
  Checks precede reads, and binary operands are evaluated left to right.
* Codec.load/store for the checked caller memory and its event log.

Exit tests nonzero. Fall and jump use unrestricted addresses. Ret represents
the complete caller-linkage idiom only. Trap raises unsupported immediately.
Its unreachable target statements distinguish malformed transfers and preserve
their tails for inversion. Check false raises badWidth at its original position.
No source instruction or operation list is carried by the target. Recover
reconstructs operands and validates by recompilation. Use mapM recover for
programs. recoverCode proves total recovery on the exact image, including
malformed inputs. recover_sound rules out acceptance outside that image.

## Standard IRSB export

Use code.mapM Native.translate for Vex.Raw.Block values or Native.invoke
for Vex.execute in withMemory mode. Standard GET/PUT, WrTmp, little-endian
memory, IMark, Exit, next and the checked Ijk_Ret suffix require no opaque
nodes or CCalls. Unique cells resolve to the latest typed SSA binding.
Partial writes use masks. Shift counts are masked before shifting and an
ITE zeros oversized shifts. Overflow uses sign bits and population count
sums individual bits.

The private guest ABI uses AMD64 offsets and reserves cc_dep1 at 152 for
CF, OF, SF, ZF and PF in successive bytes from least significant to most
significant. Pack/project implement this layout. Do not interleave AMD64
lazy-flag helpers. RIP is dispatcher state. Registers must fit 64 bits and
flags one byte. The caller memory and abstract RET semantics are those of
the repository VEX interpreter.

Export rejects malformed operations, invalid scratch accesses, unsupported
destinations, invalid markers and unrepresentable addresses, even in dead
blocks. Invoke also rejects unbounded inputs and unexpected VEX faults.
It maps memory faults, exhaustion and missing PCs to codec faults.
Four-byte stores are exportable. When reached, the VEX store raises
badWidth 32 before checking bounds. Invoke maps this to Codec.Fault.badWidth.
I32 is legal for constants and temporaries, and emitted loads are byte loads.
Other unexpected width faults still return none.

The native exporter has differential tests only. The exact-profile theorem
does not establish refinement of Vex.execute. No external LibVEX backend
or inverse for arbitrary raw IRSBs is supplied. SSA elimination of scratch
addresses makes standard export many-to-one.

## Total, reversible raw IRSB profile

Import AutoPV.IRSBThms. Use `xs.map IRSB.translate`, `IRSB.execute` and
`bs.mapM IRSB.reverse`. Build
`lake build +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSBTests`.
The runtime import is AutoPV.IRSB. The original interfaces are unchanged.
IRSB.fromIntermediate and toIntermediate bridge the two canonical images.

The target is Vex.Raw.Block with an extended guest and scalar ABI. Use the
profile executor for these blocks. Stock Vex.execute cannot implement this
ABI. No side table, opaque node, source instruction or interpreter callback
is required. Decode translates each raw statement separately to a linear
Stream. Validate checks structural equality after reassembly, including
types, operator spelling, widths, temporary numbering and transfer fields.
Equality uses an injective structural key for nested raw expressions.
Only the inverse uses origin and reconstruct. The inverse separately checks
the entire block against retranslation.

* One IMark per block. PC, length, next and exit addresses are naturals.
  Ijk_Boring next is fallthrough. A constant-true Exit distinguishes even
  an explicit jump to fallthrough. CmpNE8 tests nonzero. The canonical
  Ijk_Ret suffix denotes abstract caller linkage without a data access.
* GET and PUT use AMD64 offsets for general registers. PUT takes the
  preceding typed WrTmp. Low 32-bit writes preserve the upper part via
  replaceLow32. Byte-register, RSP and RIP writes and RIP reads fault.
  Slots 200 through 204 hold CF, OF, SF, ZF and PF independently.
  Slots 256+i are instruction-local cells keyed by i, with checked byte
  width and eight-byte write alignment. These are logical slots without
  byte overlap. IRSB.fetch and assign operate directly on numeric offsets.
* PUT 208 of a constant faults with badOperand after evaluating the RHS.
  Its payload preserves the invalid destination for inversion. PUT 209
  of I1 one faults with badWidth, zero with unsupported. Unreachable
  statements retain malformed transfers and tails. A dead COPY binding
  immediately after unsupported denotes an invalid RETURN operand.
  Invalid widths or constants can occur in the raw syntax. No stock
  LibVEX typechecking or execution is claimed for this profile.
* WrTmp IDs are dense and immutable. Only the latest binding is consumed
  directly, so execution retains one typed value. The checked scratch
  slots capture earlier values. Loads and stores use Codec.load/store
  in statement order, including the complete caller event log.
* Scalar payloads are naturals. COPY is a direct operand. Standard
  arithmetic, bitwise operations, comparisons and signed widening in
  IRSB.standard and widening call Vex.evalOp. Comparisons produce
  zero or one and the decoder folds the Iop_1Uto8 wrapper. standard_ok
  and widening_ok prove the evaluator cannot take its error fallback.
* Other expressions use pure CCalls named by nameUnary/nameBinary.
  Each takes one or two scalar operands in order. Argument widths come
  from GET/Const and the result width from the temporary declaration.
  The exact functions are Codec.Unary.eval and Binary.eval. Zero extension
  preserves oversized values, shifts zero oversized counts, boolean
  operations test nonzero, popcount counts the low input bits, and
  carry/overflow/borrow use the codec's width-specific predicates.
  Byte less-than and nonstandard widths also use helpers. These names
  are private semantics, not installed LibVEX functions. Native.translate
  expands these cases into standard expressions on its bounded domain.

IRSB.program equates complete execution results without hypotheses.
streamInv and packetInv establish structural assembly/decoding, ops lifts
scalar and cell correctness through arbitrary lists, and program lifts
instruction correctness through first-match lookup and fuel induction.
reverseCode and reverseCode_sound characterize exactly the raw image.
reverseProgram proves execution in the opposite direction for every
accepted list. intermediateProgram relates the two proof-backed executors.
These results do not cover unrelated VEX blocks or the separate Native
exporter's execution under the stock interpreter.

## Choosing a reverse path

Use IRSB.reverse to recover Codec.Instr from the exact ABI image only.
An ordinary two-byte IMark at PC 0 with next 5 is outside that image.
The ABI uses next 2 and an unconditional Exit to 5 for this transfer.

For general base Vex.Raw.Block input, use the independent
[AutoVP lowering](../AutoVP/README.md) via AutoVP.PCode.program.
It handles the ordinary jump directly and produces flat p-code,
a different vocabulary from Codec.Instr. See the
[Ghidra CLI](../../../../../../tools/ghidra-varint/auto-vp/README.md) for physical export
and [AutoFlat](../AutoFlat/README.md) for compilation back to an
executable graph and the semantic round-trip proof boundary.

The [SLEIGH importer](../../../../../../tools/ghidra-varint/auto-pv/README.md)
lowers equal-width INT_NEGATE to INT_XOR with an all-ones constant.
For bounded input, negate_xor proves the bitwise complement identity.
negate_rax proves that the lowered operation preserves all other registers,
flags, caller state and fallthrough. These lemmas cover Codec execution.
The importer and angr adapter have separate differential tests.
