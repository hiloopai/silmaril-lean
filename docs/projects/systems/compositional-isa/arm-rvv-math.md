# Arm and RISC-V vector math

The APIs in `Silmaril.Machine.VectorMath` take typed lane values. An index
starts at zero. The observation ends at the last **logical** lane. There is
no instruction decoder, register allocation, memory, dispatch or timing model.

## Profiles and operations

| Profile | Shape | Integer operations |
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

## Coverage boundaries

The SVE operations also apply to SVE2. This profile omits SVE2-specific
operations, streaming modes, NEON D vectors, Zve subsets, configuration
selection and restart. Further families are modular multiply-accumulate
and logic, rearrangement and integer reductions, saturation and fixed-point
rounding, then floating-point arithmetic and conversions. Each requires
its own width, policy and flag conditions.

The scalar foundations are Lean's `BitVec`,
[IEEE profiles](../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean) and
[approximation balls](approximation-balls.md) for numerical error bounds.
The [packed datatype codec](x86-datatype.md) provides lossless low-lane-first
x86 views. The Arm and RVV headers are independent of x86.

## Verification and references

```sh
for topic in Arm RVV; do
  m=Silmaril.Machine.VectorMath.$topic.Examples
  lake build --wfail +$m && lake env leanchecker --fresh "$m" || exit 1
done
```

* [Arm Neon intrinsics reference](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html)
* [Arm C Language Extensions](https://arm-software.github.io/acle/main/acle.html), SVE predication
* [RISC-V Vector Extension 1.0](https://github.com/riscvarchive/riscv-v-spec/blob/v1.0/v-spec.adoc),
  §§3.4, 5.4, 11.1 and 11.8
