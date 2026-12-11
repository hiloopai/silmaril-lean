# Additional SSE and AVX register forms

Use the [register profile and Intel references](x86-intrinsics.md).
[Variants.Defs](../../../../Silmaril/X86/Intrinsics/Variants/Defs.lean)
extends the core profile to these mathematical operand alternatives.
There is no MMX/x87 state transition.

## SSE register alternatives with MM operands

| Feature | Register family | Entry |
| --- | --- | --- |
| SSE, SSE2 | CVTPI2PS/PD, CVT(T)PS/PD2PI | `MM.piToSingle`, `piToDouble`, `toPI` |
| SSE | PMOVMSKB | `(MM.words .byte).movMask` |
| SSE2 | MOVDQ2Q, MOVQ2DQ | `BitVec.setWidth` to 64 or 128 |
| SSE2 | PADDQ, PSUBQ, PMULUDQ | `Words.arith` with `MM.words .qword`, `MM.mulLowDwords` |
| SSSE3 | PABS, PSIGN, PMULHRSW, PMADDUBSW | `Words.arith`, `Words.dot` with 64-bit witnesses |
| SSSE3 | PSHUFB, PALIGNR, PHADD/PHSUB W/D/SW | `MM.shuffleBytes`, `align`, `horizontal` |

CVTPI2PS preserves the high qword. CVTPI2PD writes both doubles.
MMX PSHUFB uses three selection bits and the high zero bit.
MMX horizontal operators use a single 64-bit block.

## AVX_VNNI_INT8 and AVX_VNNI_INT16

For VEX XMM and YMM, VPDPBSSD/S, VPDPBSUD/S, VPDPWSUD/S and
VPDPWUSD/S use `Words.dot` with the two source signednesses
in mnemonic order, a signed dword accumulator and optional final
signed saturation. VPDPBUUD/S and VPDPWUUD/S use
`Words.unsignedDot` with unsigned accumulation and optional
unsigned saturation.

These newer forms use the [Intel Intrinsics Guide 3.6.9 operation listings](https://www.intel.com/content/dam/develop/public/us/en/include/intrinsics-guide/data-latest.xml),
SHA-256 `6762a50652a35ef663fd532ed83b789d19bbc2ac7e94b1771f19d666d96c2c30`.
For VPDPWUUDS the guide's prose says signed, while its operation
uses UNSIGNED_DWORD_SATURATE. This model follows the operation.

[Variants.Thms](../../../../Silmaril/X86/Intrinsics/Variants/Thms.lean)
proves the high-qword preservation law and projects both the byte
shuffle and unsigned accumulation.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Variants.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Variants.Examples
```
