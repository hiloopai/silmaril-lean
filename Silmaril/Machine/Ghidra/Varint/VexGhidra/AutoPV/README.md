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

The native exporter has differential tests only. The exact-profile theorem
does not establish refinement of Vex.execute. No external LibVEX backend
or inverse for arbitrary raw IRSBs is supplied. SSA elimination of scratch
addresses makes standard export many-to-one.
