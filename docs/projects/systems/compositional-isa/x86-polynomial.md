# x86 polynomial register operations

See the [register profile](x86-intrinsics.md) for the pinned Intel
instruction reference and mask convention.
[Polynomial.Defs](../../../../Silmaril/X86/Intrinsics/Polynomial/Defs.lean)
uses the existing [GF(2) polynomial operations](../../../../Silmaril/Formats/Compression/Checksum/GF2Poly.lean)
and [CRC32C](../../../../Silmaril/Crypto/CRC32C.lean).

| Register family | Entry | Operation |
| --- | --- | --- |
| [V]PCLMULQDQ | `clmul` | Carry-less product of one qword from each 128-bit block. Immediate bits 0 and 4 select high halves |
| [V]GF2P8MULB | `mul` | Byte products modulo polynomial 0x11b |
| [V]GF2P8AFFINEQB, [V]GF2P8AFFINEINVQB | `affine` | Optional power 254 in the same field before applying the matrix and immediate bias |
| CRC32 | `crc` | SSE4.2, byte/word/dword/qword into a supplied low 32-bit accumulator. No initial or final complement |

PCLMULQDQ uses its own feature, plus AVX for VEX XMM. VEX YMM
requires VPCLMULQDQ. EVEX uses VPCLMULQDQ and AVX512F, with VL
for shorter forms. There is no writemask for this family. GFNI uses
its own feature, plus AVX for VEX or AVX512F for EVEX, with VL for
shorter EVEX forms. EVEX GFNI masks individual output bytes.

The affine matrix changes every eight bytes. Matrix byte 7 produces
output bit zero. Zero maps to zero in the inversion stage.
[Polynomial.Thms](../../../../Silmaril/X86/Intrinsics/Polynomial/Thms.lean)
proves this row selection, independence of unused immediate bits
and independence from other 128-bit blocks. The byte inversion
algorithm is executable. A field-theoretic inverse law is outside
these projection results.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Polynomial.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Polynomial.Examples
```
