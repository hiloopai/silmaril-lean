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

## State-local instructions

[PureOp][pure] has no CPU or memory parameter. `eval` returns either the
complete next local state or a fault/unmodeled outcome. A held result retires
with status changes. ES can then fault the next waiting instruction with
the exact status word. Non-waiting FNINIT and FNCLEX skip this check.

| Forms | Local contract |
| --- | --- |
| FCHS | Reuses [fchsX87][fchs] for both occupied and empty ST(0), including masked and unmasked underflow. |
| FINCSTP, FDECSTP, FWAIT, FNINIT, FNCLEX | TOP and C1, pending check, reset or clear as in the feature machine. |
| FLD ST(i), FST(P) ST(i) | Source underflow, stack overflow, destination tag and conditional pop. |
| Register ADD, MUL, SUB(R), DIV(R) | Both destination directions and the ST(i) pop forms. Reuses precision, rounding, arithmetic and exception disposition. Reserved precision and unmodeled register results stay unmodeled. |

[`pure_exec`][pure-thms] identifies the full decoded `Fpu.exec` outcome with
`commit` of the projected computation. Success installs x87, advances RIP by
the supplied length and preserves memory. Faults have no successor. The
theorem does not require ordinary inputs or masked exceptions. `fetched_fchs`
specializes the [typed D9 E0 proof][typed] under disjoint decoders including
x87, successful fetch, enabled x87, clear ES and occupied ST(0). It identifies
the complete retirement, sign bit, encoding class and negated datum.

FNSTSW AX writes the integer core. FCMOVcc reads flags and F(U)COMI(P)
writes flags. These instructions require a larger footprint. The remaining
local opcodes are outside this family.

## Verification

From the repository root with the pinned Lean toolchain, run

```sh
m=Silmaril.Machine.ArchFragment.X86.X87State
lake build --wfail +$m.Checks +$m.Pure.Checks
lake env leanchecker Silmaril.Machine.ArchFragment.X87State "$m" \
  Silmaril.Proofs.Machine.ArchFragment.X86.X87State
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
[pure]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Pure/Defs.lean
[pure-thms]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Pure/Thms.lean
[fchs]: ../../../../Silmaril/Machine/ArchFragment/X86/Defs.lean
[typed]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Extended80/Thms.lean
