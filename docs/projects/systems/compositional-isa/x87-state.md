# Compositional x87 state

## Storage and the CPU boundary

The [physical bank][bank] has eight slots indexed by `Fin 8`. Its only dependencies
are the functional register file and [two-word storage][storage]. No operation on
the bank decodes a number. Signs of zeros, explicit integer bits, unsupported
encodings, NaN payloads and bits in empty slots all survive. The [update laws][laws]
give read-after-write, the frame at other indices, shadowing and commutation.

`State` extends the bank with the exact status, control and full tag words of
[Features.X87][features]. TOP lives in status bits 13–11. Logical ST(i) selects
physical (TOP + i) mod 8. Tag 3 denotes empty. ES (status bit 7) signals a
pending exception. The control word supplies masks, precision and rounding.
This model contains no heap, instruction pointer, opcode or operand address.
The feature machine omits the last-instruction and last-data fields FIP, FOP
and FDP. Adding those fields would require a new contract with the CPU.

The [adapter][adapter] reuses the [x86 stack rules][exec]. Structural push
decrements TOP and writes ST(0) with a computed tag. Pop marks the old ST(0)
empty and increments TOP without erasing data. Neither primitive checks for
an exception. The calling instruction chooses delivery, hold or fault.

The [bridge theorems][bridge] prove both round trips on arbitrary states,
including inconsistent tags, and identify the complete physical image and each
environment word. Installation preserves the whole integer core (including
RIP and flags), ZMM, opmask and MXCSR. Retirement is a separate operation.

## Verification

From the repository root with the pinned Lean toolchain, run

```sh
m=Silmaril.Machine.ArchFragment.X86.X87State
lake build --wfail +$m.Checks
for s in Defs Thms Checks; do lake env leanchecker "$m.$s" || exit 1; done
```

The [kernel examples][checks] exercise both directions of TOP wraparound and
preservation of a pseudo-NaN after pop.

[bank]: ../../../../Silmaril/Machine/ArchFragment/X87State/Defs.lean
[storage]: ../../../../Silmaril/Numeric/Ieee754/X87Extended80/Storage.lean
[laws]: ../../../../Silmaril/Machine/ArchFragment/X87State/Thms.lean
[features]: ../../../../Silmaril/X86/Features/State.lean
[adapter]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Defs.lean
[bridge]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Thms.lean
[checks]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Checks.lean
[exec]: ../../../../Silmaril/X86/Features/Ext/X87/Semantics.lean
