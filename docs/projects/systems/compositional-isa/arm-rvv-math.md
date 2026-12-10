# Arm and RISC-V vector math

The APIs in `Silmaril.Machine.VectorMath` take typed lane values. An index
starts at zero. The observation ends at the last **logical** lane. There is
no instruction decoder, register allocation, memory, dispatch or timing model.

## Profiles and operations

| Profile | Shape | Basic operations |
| --- | --- | --- |
| [AArch64 AdvSIMD](../../../../Silmaril/Machine/VectorMath/Arm/Defs.lean) | `Neon.Data e`, 128 bits | `add`, `cmeq` |
| [Non-streaming SVE](../../../../Silmaril/Machine/VectorMath/Arm/Defs.lean) | `Sve.Data s`, 1–16 multiples of 128 bits | `select`, `add`, `cmpeq` |
| [RVV 1.0 V](../../../../Silmaril/Machine/VectorMath/RVV/Defs.lean) | `Rvv.Data s`, ELEN = 64, VLEN = 128 × 2^k, 0 ≤ k ≤ 9 | `vadd`, `vmseq`, `write` |

Element width is 8, 16, 32 or 64 bits. Addition wraps modulo 2^width
and equality compares the whole lane. Neither raises a saturation or FP
flag. The [Arm](../../../../Silmaril/Machine/VectorMath/Arm/Thms.lean)
and [RVV](../../../../Silmaril/Machine/VectorMath/RVV/Thms.lean)
headers prove exact tiling. In RVV, VLMAX × SEW = VLEN × LMUL.
LMUL ranges from 1/8 to 8 in powers of two with SEW ≤ ELEN × LMUL.
The caller supplies VL in [0, VLMAX]. **vstart = 0** throughout.
Fractional-group padding and mask bits beyond VLMAX are unobserved.

## Inactive lanes

* NEON equality yields all ones or zero. SVE uses one Boolean per element
  after predicate projection and clears disabled comparison bits. For
  `Sve.add pg off x y`, use `off = x` for merging or a constant zero for
  zeroing. Quantifying over `off` gives the don't-care value contract,
  proved by `select_range`.
* RVV enables a lane below VL when its mask bit is true. Use an all-true
  mask for unmasked operations. Masked-off body and tail data have separate
  policies. `write_range` shows that varying `ones` realizes precisely
  `DataResult`, including mixed choices of retaining old lanes and writing
  all ones. At VL = 0 the entire destination is preserved.
* `CompareResult` ignores the data tail policy. With nonzero VL, tail bits
  can also take the comparison result as if VL were VLMAX. `vmseq` is one
  permitted witness that retains all inactive bits. This relation is specific
  to comparisons. Mask-logical operations have different tail rules.

## Same-width integers and horizontal operations

The carriers are [Numeric.Vec](vec.md) with profile-specific lengths.
[Integer](../../../../Silmaril/Machine/VectorMath/Integer/Thms.lean) and
[Horizontal](../../../../Silmaril/Machine/VectorMath/Horizontal/Thms.lean)
use its zip, selection, gather, shuffle and seeded reduction operations.

| Family | NEON Q | SVE / SVE2 | RVV |
| --- | --- | --- | --- |
| Subtract, AND, OR, XOR | `binary` | `binary` with explicit inactive input | `binary` with data policies |
| Modular multiply-accumulate | `mla`, 8–32 bits | `mla`, merging | `vmacc`, old destination is the accumulator |
| Unsigned saturating add | `uqadd`, `qcAfterUqadd` | `uqadd`, merging in SVE2, all enabled in SVE | `vsaddu`, `vxsatAfterVsaddu` |
| Rounded unsigned average | — | — | `vaaddu` |
| Rearrangement | `ext` at a whole-lane offset | `rev` across the full length | `vrgather` with SEW-bit indices |
| Horizontal sum | `sum` via ADDV or two-lane ADDP | `uaddv` into 64 bits | `vredsum` with explicit seed |

Saturation clamps at the unsigned maximum. The sticky NEON QC and RVV
vxsat theorems characterize exactly when each bit is set. RVV tests
active lanes only. SVE saturating add leaves QC unchanged. RVV VAADDU
forms the full sum, then discards one bit using vxrm. RNU rounds ties up,
RNE to even, RDN down and ROD to odd. The rounded result provably fits.

EXT with equal inputs rotates, and REV is an involution. Gather can read
source lanes past VL and returns zero for indices at or above VLMAX.
An 8-bit index cannot address lanes past 255. VREDSUM observes destination
element zero only. Zero VL retains its old value. Positive VL with no active
inputs returns the seed. Sums wrap at the destination width.

## Coverage boundaries

This profile omits streaming modes, NEON D vectors, Zve subsets,
configuration selection and restart. Signed saturation, narrowing and
widening groups, other fixed-point shifts, mask-logical destinations,
floating-point operations and conversions remain outside these headers.

The scalar foundations are Lean's `BitVec`,
[IEEE profiles](../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean) and
[approximation balls](approximation-balls.md) for numerical error bounds.
The [packed datatype codec](x86-datatype.md) provides lossless low-lane-first
x86 views. The Arm and RVV headers are independent of x86.

## Verification and references

```sh
for topic in Arm RVV Integer Horizontal; do
  m=Silmaril.Machine.VectorMath.$topic.Examples
  lake build --wfail +$m && lake env leanchecker --fresh "$m" || exit 1
done
```

* [Arm Neon intrinsics reference](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html)
* [Arm C Language Extensions](https://arm-software.github.io/acle/main/acle.html), SVE predication
* [RISC-V Vector Extension 1.0](https://github.com/riscvarchive/riscv-v-spec/blob/v1.0/v-spec.adoc),
  §§3, 5, 11, 12, 14 and 16
