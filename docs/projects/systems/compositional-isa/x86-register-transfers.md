# x86 register transfers and bit selection

Use the [packed intrinsics profile and Intel references](x86-intrinsics.md).
[Move.Defs](../../../../Silmaril/X86/Intrinsics/Move/Defs.lean) and
[Move.Thms](../../../../Silmaril/X86/Intrinsics/Move/Thms.lean) model
register operands only. A transfer observes the selected image even for
a signaling NaN. No address, alignment, fault or flag state is involved.

| Register family | Entry | Interpretation |
| --- | --- | --- |
| [V]MOVAPS/UPS/APD/UPD/DQA/DQU including EVEX element sizes | `Move.packed` | Select mask granularity by opcode. Identity when unmasked |
| [V]MOVSS/SD, VMOVSH | `Move.scalar` | Low slot of x, upper slots of upper, old for merging. Legacy upper = old |
| [V]MOVD/Q, VMOVW, KMOV | `Move.low` | Explicit transfer width. High result bits clear |
| [V]MOVHLPS/LHPS | `Move.half` | y supplies the moved half, x the other half |
| [V]PINSR/PEXTR, EXTRACTPS | `Move.insert`, `Move.extract` | Index modulo slot count. Truncate GPR sources and zero-extend narrow GPR results |
| [V]INSERTPS | `Move.insertPS` | imm8 bits 7–6 select source, 5–4 target, 3–0 positions to clear after insertion |
| VINSERT/VEXTRACT F/I128, F/I32x4, F/I64x2, F/I32x8, F/I64x4 | `Move.insertBlock`, `Move.extractBlock` | Index modulo block count. EVEX writemask applies to the entire result |
| VPBROADCASTMB2Q/MW2D | `Move.broadcastK` | Zero-extend the low 8 or 16 mask bits |
| VPCONFLICTD/Q, VP2INTERSECTD/Q | `Words.conflict`, `Words.intersect` | All earlier equal elements or membership in the other image |
| VPMULTISHIFTQB, VPSHUFBITQMB | `Words.multiShift`, `Words.shuffleBits` | Control byte modulo 64 selects a wrapping byte window or a single bit in the containing qword |

SSE and SSE2 provide the baseline transfers. SSE4.1 adds INSERTPS,
EXTRACTPS and B/D/Q insert/extract. VEX uses AVX for F128 and AVX2 for
I128 block transfers. EVEX uses F or DQ according to block shape, BW
for byte/word moves, FP16 for VMOVW/SH, CD for mask broadcasts and
conflicts, VP2INTERSECT for intersection, VBMI for MULTISHIFT and
BITALG for SHUFBIT. Shorter packed forms generally require VL.

The theorems prove extraction after insertion for arbitrary immediates
and characterize each active conflict and intersection bit. Writemasking
a conflict result does not remove that input from later comparisons.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Move.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Move.Examples
```
