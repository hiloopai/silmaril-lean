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

## Same-width floating point

The [FP header](../../../../Silmaril/Machine/VectorMath/FP/Thms.lean)
accepts `FP.Format.single` at 32 bits or `double` at 64 bits.
`Neon.fp`, `Sve.fp` and `Rvv.fp` return typed IEEE encodings and five
newly raised flags per lane. `FP.raised` takes their union. There is no
implicit update of a control register. Use IEEE `Flags.union` for sticky
status. Input-denormal status, QC, vxsat and traps are separate.

| `FP.Op` | AArch64 | RVV |
| --- | --- | --- |
| `add`, `sub`, `mul`, `div` | FADD, FSUB, FMUL, FDIV | VFADD, VFSUB, VFMUL, VFDIV |
| `fma x y z` | FMLA | VFMACC |
| `signed`, `unsigned` | SCVTF, UCVTF | VFCVT.F.X.V, VFCVT.F.XU.V |

Inputs to the conversions are unscaled same-width integers. FMA computes
x × y + z with one rounding. Use z as the old destination for VFMACC and
as the inactive input for merging FMLA. In a destructive binary SVE form
supply the corresponding first operand as the merging input. A positive
zero vector models zeroing. The FP contract requires suppression of
inactive exceptions. It makes no assertion about an implementation free
to evaluate additional lanes of an ACLE don't-care operation.

* Arm assumes FPCR.DN = 1, FZ = FIZ = AH = 0 and exceptions untrapped.
  The four FPCR rounding directions are represented by `FP.ArmMode`.
  Tininess is detected before rounding.
* RVV assumes a valid resolved frm (including nearest, ties away), gradual
  underflow and tininess after rounding. The flag union describes newly
  raised fflags. `fp_write` identifies the output bits with the integer
  destination policy. `fp_fma_active` identifies the active fields and flags
  with the proved scalar RISC-V profile.

Both profiles use a positive canonical quiet NaN and signal invalid for
infinity times zero even with a quiet NaN addend. At a common rounding
direction `Op.arm_value` proves equality of result encodings, while
`Op.arm_eq_iff` requires equality of underflow for full result equality.
The [examples](../../../../Silmaril/Machine/VectorMath/FP/Examples.lean)
include a product just below the smallest normal that distinguishes the
tininess conventions. Predicated flag theorems quantify over active lanes
only, including when an agnostic choice writes all ones.

## Portable lane proofs and error bounds

Import [Lanes.Thms](../../../../Silmaril/Machine/VectorMath/Lanes/Thms.lean)
to project a composition using `simp only [devectorize]`. These rules are
opt-in. They leave the control predicates and scalar overflow tests visible.
[Examples](../../../../Silmaril/Machine/VectorMath/Lanes/Examples.lean)
follow the lane index through reversal, masking, integer MAC and conversion.

* The MAC theorems identify the modular results with `Vec.Word.mul` and
  `Vec.Word.add`. For RVV the theorem chooses the permitted witness
  that retains inactive lanes.
* All seven RVV FP operations call `Vec.IEEE`. `Op.riscv_eq_deliver`
  identifies the entire result with scalar IEEE delivery. This includes
  signed zeros, canonical NaNs and per-lane flags. `Rvv.fp_raised_deliver`
  gives the union of active scalar flags.
* SVE and RVV use `Vec.IEEE.masked` with their respective inactive
  values. The `fp_lane` theorems specify result selection, with no claim
  about evaluation order. `Rvv.fp_zero` preserves every old encoding and
  clears every lane's newly raised flags. Arm retains a separate scalar
  delivery because before-rounding tininess can change underflow.

[Enclosure.Thms](../../../../Silmaril/Machine/VectorMath/Enclosure/Thms.lean)
adds an optional link to [binary error balls](approximation-balls.md).
Given a matching FMA lane value and successful outward rounding of the
radius, `FP.fma_enclosure` proves that the stored center equals that
lane and the ball contains u × v + w for every triple in the input balls.
The radius covers the displacement from the exact ball center. The
[examples](../../../../Silmaril/Machine/VectorMath/Enclosure/Examples.lean)
discharge the matching condition for active SVE FMLA, store a half-ulp
rounding error and reject an infinite center. The assertion concerns
real values and carries no flag equivalence.

## Optional packed x86 comparison

[Relations.Thms](../../../../Silmaril/Machine/VectorMath/Relations/Thms.lean)
compares add, subtract, multiply and divide with the
[x86 packed intrinsics](x86-intrinsics.md). The rest of the Arm and RVV
library has no x86 dependency. `Relations.Packed` carries an XMM, YMM or
ZMM layout, the two sources, an old destination, a writemask and a proof
that the lane counts coincide. Lane zero occupies the low bits.
`Packed.read_packVec` proves that transporting a tuple to the
[packed vector codec](../../../../Silmaril/X86/Datatype/Vec/Thms.lean)
and reading it back restores all lanes, including NaN payloads.
`observed` reads back the entire packed result and its five flags per lane.

Use a common supplied rounding direction with DAZ, FTZ and SAE off.
`NonNaN` excludes active NaN **results**, including invalid operations on
non-NaN inputs. It permits arbitrary inactive encodings.

* `arm_active_value` compares active encodings even when underflow
  differs. `neon_eq` compares complete results with all lanes enabled
  and equal underflow. `sve_eq_iff` matches the x86 mask and fallback
  and makes equal active underflow necessary and sufficient.
* `rvv_eq` compares complete results if the mask including the VL cutoff
  coincides and each inactive choice matches the x86 fallback. It does
  not equate every agnostic choice with a deterministic merge or zero.

The [worked example](../../../../Silmaril/Machine/VectorMath/Relations/Examples.lean)
compares YMM, two SVE quads and RVV with VLEN = 128 and LMUL = 2.
It also exhibits a payload difference when the NaN check fails.
These are equalities of mathematical observations. They do not assert
instruction availability or prescribe a length for scalable vectors.
The comparison excludes scalar x86 forms, FMA and status outside the
five IEEE exceptions.

## Coverage boundaries

This profile omits streaming modes, NEON D vectors, Zve subsets,
configuration selection and restart. Integer ordering comparisons, signed
saturation, narrowing and
widening groups, other fixed-point shifts, mask-logical destinations,
FP16, other FP control settings, FP comparisons, FP-to-integer and
precision-changing conversions, estimates, square root and FP reductions
remain outside these headers.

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
lake build --wfail +Silmaril.Machine.VectorMath.FP.Examples
lake env leanchecker --verbose Silmaril.Machine.VectorMath.FP
lake build --wfail +Silmaril.Machine.VectorMath.Relations.Examples
lake env leanchecker --verbose Silmaril.Machine.VectorMath.Relations
lake env leanchecker --verbose Silmaril.Proofs.Machine.VectorMath.Relations
for topic in Lanes Enclosure; do
  m=Silmaril.Machine.VectorMath.$topic
  lake build --wfail +$m.Examples && lake env leanchecker --verbose "$m" || exit 1
done
```

* [Arm A-profile Architecture Reference Manual](https://developer.arm.com/documentation/ddi0487/latest/), FPCR and floating-point shared pseudocode
* [Arm Neon intrinsics reference](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html)
* [Arm C Language Extensions](https://arm-software.github.io/acle/main/acle.html), SVE predication
* [RISC-V Vector Extension 1.0](https://github.com/riscvarchive/riscv-v-spec/blob/v1.0/v-spec.adoc),
  §§3, 5 and 11–16
