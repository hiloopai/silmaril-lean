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
`Std.Fields.frac` field includes `J`.

The Lean structure specifies two word values. Its field order does not specify
byte offsets, alignment or allocation size. For example, the
[System V AMD64 ABI](../../../../Silmaril/Machine/SystemV/Abi/Defs.lean)
uses a 16-byte slot for x87 `long double`. Only the low ten bytes carry
the value. The six padding bytes are outside the register codec.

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

* `toBits_bijective` covers every pair of words and every register image.
  Both register round trips and the bounded field round trip hold.
  `fields_eq_ofNat` and `fields_toNat` identify the codec with standard
  field unpacking and packing.
* `datum_finite` and `pseudoDenormal_normalizes` give the exact value and the
  effect of changing exponent zero to one when `J` is set.
* The [ISA bridge](../../../../Silmaril/X86/Features/Ext/X87/Extended80/Thms.lean)
  proves `Fpu.classify_toBits`, `Fpu.datum_of_fin` and agreement of the NaN,
  signaling-NaN and denormal-operand predicates. Only the storage module
  enters the [arithmetic code](../../../../Silmaril/X86/Features/Ext/X87/Arith.lean).

## Rounding and migration

`Fpu.Extended80.packRounded` constructs the two words directly from a rounded
dyadic magnitude. `Fpu.Extended80.roundExt` calls the existing `Fpu.round`
and returns the words, exceptions, C1 and tininess. This path never constructs
a `BitVec 80`. PC 24, 53 and 64 all use the same encoding.

Register state and instruction entry points still use packed images.
`Fpu.pack80` and `Fpu.roundExt` join the words at that boundary.
`Extended80.Result.ofPacked` and `toPacked` are inverses on every image and
all flag combinations. `pack80_eq` and `roundExt_eq` recover the original
branch equations for symbolic inputs. Both rounding APIs expose
`roundExt_finite` for a known finite outcome. Keep raw input words unchanged
when moving additional arithmetic paths across this boundary.

For numerical reasoning, use [`Precision.Extended80`](../../../../Silmaril/Numeric/Ieee754/Precision/Extended80/Thms.lean)
and [`Std.BinFormat.x87Extended`](../../../../Silmaril/Numeric/Ieee754/Std/Format.lean).
The adapter laws establish preservation of the ISA model. They do not establish
equivalence of `Fpu.round` with `Std.RoundSpec` or rule out double rounding
when a wide intermediate is stored to binary64. The storage type has no
arithmetic or numeric literal instances.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.X87Extended80.Examples \
  +Silmaril.X86.Features.Ext.X87.Extended80.Thms \
  +Silmaril.X86.Features.Ext.X87.Extended80.Examples
```

## Measuring cost

Run `python3 -IB benchmarks/x87-extended80/bench.py` from the repository root.
The [benchmark](../../../../benchmarks/x87-extended80/bench.py) builds an optional
native executable using a temporary copy of the root Lake configuration.
It checks the same seven precision and flag examples in compiled code and
in the kernel. The native run also checks 1,024 register round trips.

The CSV gives nanoseconds per batch and a checked digest. The first three
workloads read sign, exponent and J from resident words, resident packed images
or packed images split before each read. The other two round at PC 53 and
read those fields and C1. Both paths use the same rounding engine.
One warm-up precedes five trials with alternating order. Native timing includes
the scan over 1,024 inputs. Kernel timing uses the [shared harness](../../../../benchmarks/harness.py)
to check sums over 128 field reads or 16 rounding results. Compare like
workloads within each engine. These measurements exclude instruction execution
and cannot predict the cost of changing the register file.

Reference — [Intel 64 and IA-32 Architectures Software Developer's Manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html),
Vol. 1, §§4.2.2 and 8.2.2, Table 8-3.
