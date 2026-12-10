# x87 double-extended precision

`Silmaril.Numeric.Ieee754.X87Extended80` stores a complete 80-bit encoding.
Import [Storage](../../../../Silmaril/Numeric/Ieee754/X87Extended80/Storage.lean)
for the two words and the register codec, [Defs](../../../../Silmaril/Numeric/Ieee754/X87Extended80/Defs.lean)
for interpretation, or [Thms](../../../../Silmaril/Numeric/Ieee754/X87Extended80/Thms.lean)
for the laws.

```lean
import Silmaril.Numeric.Ieee754.X87Extended80.Thms
open Silmaril.Numeric.Ieee754

-- Negative one has biased exponent 16383 and the explicit integer bit set.
example : (⟨0xBFFF, 0x8000000000000000⟩ : X87Extended80).toBits =
    0xBFFF8000000000000000#80 := by decide +kernel
```

## Encoding and value

`signExp : UInt16` stores sign and biased exponent `E`.
`significand : UInt64` stores the full significand `M`, including the
integer bit `J` at bit 63. `toBits` concatenates the words in that order.
`ofBits` is its inverse on **every** register image. `pack` and `ofFields`
truncate oversized natural numbers separately to 15 and 64 bits. The
`Std.Fields.frac` field includes `J`. No host memory layout or padding is assumed.

Equality compares all bits. `classify` uses the existing
[standard x87 encoding](../../../../Silmaril/Numeric/Ieee754/Std/Encoding.lean).
The table gives the 80387+ reading. Every row permits either sign.

| E | J | Remaining bits | Class |
|---|---|---|---|
| 0 | 0 | zero / nonzero | zero / denormal |
| 0 | 1 | any | pseudo-denormal |
| 1–32766 | 1 | any | normal |
| 1–32766 | 0 | any | unnormal (unsupported) |
| 32767 | 1 | zero | infinity |
| 32767 | 1 | nonzero | quiet NaN if bit 62 is set, signaling NaN otherwise |
| 32767 | 0 | zero / nonzero | pseudo-infinity / pseudo-NaN (both unsupported) |

`datum` uses `Std.X87.decode .hardware`. The numerical carrier `Std.Datum`
keeps the sign separately, including for zero. Finite magnitudes are exactly
`M × 2^(max(E, 1) − 16446)`. NaN data retain signaling status only.
Unsupported images yield `.nan true` as an invalid-operand marker.
`Std.X87.isNaN .hardware` is false for those images.

`canonical?` returns a supported **encoding**. It rejects the three unsupported
classes, rewrites pseudo-denormals to exponent one, and preserves all other
images, including NaN signs and payloads. Successful normalization is idempotent
and preserves `datum`. The canonical images have `J` set exactly when `E`
is nonzero (`canonical?_eq_some_self_iff`). Keep the original image for instruction execution.
The ISA counts pseudo-denormals as denormal operands even though their canonical
encodings are normal.

## Proof status

* Both register round trips and the bounded field round trip hold.
  `fields_eq_ofNat` and `fields_toNat` identify the codec with standard
  field unpacking and packing.
* `datum_finite` and `pseudoDenormal_normalizes` give the exact value and the
  effect of changing exponent zero to one when `J` is set.
* The [ISA bridge](../../../../Silmaril/X86/Features/Ext/X87/Extended80/Thms.lean)
  proves `Fpu.classify_toBits`, `Fpu.datum_of_fin` and agreement of the NaN,
  signaling-NaN and denormal-operand predicates. Only the storage module
  enters the [arithmetic code](../../../../Silmaril/X86/Features/Ext/X87/Arith.lean).

The numerical format is [`Std.BinFormat.x87Extended`](../../../../Silmaril/Numeric/Ieee754/Std/Format.lean).
The 24-, 53- and 64-bit precision settings affect rounding in the ISA.
All use the same register layout. These representation proofs leave rounding,
exception delivery and arithmetic correctness to separate developments.
The storage type has no arithmetic or numeric literal instances.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.X87Extended80.Examples \
  +Silmaril.X86.Features.Ext.X87.Extended80.Thms \
  +Silmaril.X86.Features.Ext.X87.Extended80.Examples
```

Reference — [Intel 64 and IA-32 Architectures Software Developer's Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html),
Vol. 1, §§4.2.2 and 8.2.2, Table 8-3.
