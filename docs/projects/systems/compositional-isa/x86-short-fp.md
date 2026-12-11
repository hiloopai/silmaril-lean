# BF16 and complex FP16 register operations

Use the [register profile and Intel references](x86-intrinsics.md).
[Short.Defs](../../../../Silmaril/X86/Intrinsics/Short/Defs.lean)
uses the existing Binary16, Binary32 and BFloat16 carriers.

| Family | Feature | Entry |
| --- | --- | --- |
| VCVTNEPS2BF16, VCVTNE2PS2BF16 | AVX512_BF16 | `narrow`, `narrowTwo` |
| VDPBF16PS | AVX512_BF16 | `dotBF` |
| VFMULCPH/CSH, VFCMULCPH/CSH, VFMADDCPH/CSH, VFCMADDCPH/CSH | AVX512_FP16 | `complex` |

Shorter EVEX packed forms require VL. VEX VCVTNEPS2BF16 uses
AVX_NE_CONVERT with no writemask. The source width determines the
number of conversions. Choose XMM for an XMM or YMM source and YMM
for a ZMM source. In two-source conversion the second source fills the
low half of the whole register.

BF16 uses fixed nearest-even, sign-preserving flush to zero and no
exception reporting. VDPBF16PS widens the raw BF16 fields and performs
two binary32 fused steps with DAZ/FTZ, high pair first. The low pair
can override the high pair's NaN, as in Intel Table 5-1.

Complex binary16 uses adjacent real (low) and imaginary (high) words.
The first multiplication, or fused accumulation for MADD, rounds before
the second fused step. Conjugation applies to the second source.
The scalar form copies the first source above the low pair. The per-lane
flags are the union for the two components including both steps.
As in the arithmetic profile, competing NaNs use the ordered x86
scalar policy. No implementation-independent NaN priority is claimed
for the complex instructions.

[Short.Thms](../../../../Silmaril/X86/Intrinsics/Short/Thms.lean)
proves two-source selection, empty BF16 dot-product flags and active
and inactive complex-pair projection.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Short.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Short.Examples
```
