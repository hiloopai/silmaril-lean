# AVX-512 floating-point transforms

Use the [register profile and Intel references](x86-intrinsics.md).
[Special.Defs](../../../../Silmaril/X86/Intrinsics/Special/Defs.lean)
adds `FP.transform` and `FP.fixup` with the same mask, scalar upper
copy, per-element exceptions and SAE convention as `FP.run`.
Unary operations read y. The upper scalar slots copy x.

| Register operation | Feature for PS/PD/SS/SD | Rule |
| --- | --- | --- |
| VGETEXP | AVX512F | Exponent of the normalized magnitude. Both zeros give negative infinity without a divide-by-zero flag |
| VGETMANT | AVX512F | Bits 1–0 choose the interval, bit 2 clears the sign, bit 3 rejects negative nonzero operands |
| VRNDSCALE, VREDUCE | AVX512F, AVX512DQ respectively | High nibble sets fractional places M. Low bits use ROUND direction and precision control |
| VRANGE | AVX512DQ | Bits 1–0 select the extremum, bits 3–2 its sign. Signaling NaNs bypass the sign control |
| VSCALEF | AVX512F | Scale x by a power of two with exponent floor(y) |
| VFIXUPIMM | AVX512F | Token from x indexes a nibble in the low dword of each table element. Output may preserve d. Scalar upper slots copy x |

Add VL for shorter packed forms. PH/SH variants of GETEXP, GETMANT,
RNDSCALE, REDUCE and SCALEF require AVX512_FP16. Only SCALEF uses
embedded rounding here. Use the separate SAE switch on supporting
forms. The transformation rules follow the mnemonic entries and
Tables 5-5–7, 5-13–15, 5-19 and 5-29 of the pinned SDM.

The fractional grid uses exact scaling, avoiding intermediate overflow.
RNDSCALE reports loss of fractional bits. REDUCE subtracts the rounded
grid point and reports inexact delivery of the residual. Infinity reduces
to positive zero. Bit 3 suppresses precision. These are mathematical
flag conventions for the non-trapping profile.

SCALEF limits finite exponents to ±4096 before rational exponentiation.
[Special.Thms](../../../../Silmaril/X86/Intrinsics/Special/Thms.lean)
proves that this clipping preserves the IEEE result and all five flags
for binary16/32/64, for every integer exponent and rounding mode.
For a nonzero finite value, both large positive exponents give magnitudes
at least 2²⁰⁴⁸. Both large negative exponents give magnitudes strictly
below half the least subnormal. Directed rounding can still deliver a
subnormal in the latter case.

`scale_finite_exponent` proves agreement with IEEE scaling by floor(y)
for any finite y and non-NaN x in these formats. NaN payload choices
and infinite exponents have separate rules. The FIXUP response for π/2
uses the nearest binary32 or binary64 encoding. The immediate controls
fault reporting independently of response selection. No result here
asserts processor conformance or applies to arbitrary wider formats.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Special.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Special.Examples
```
