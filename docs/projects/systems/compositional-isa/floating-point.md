# Floating point for architecture fragments

**Implemented in Numeric.** Use [`Ieee754.Defs`][defs] for executable code and
[`Ieee754.Thms`][thms] for proofs. The definitions depend on the
[standard binary core][std] and its dependencies. They import no ISA consumer,
test suite or external floating-point library. The original
[`Ieee754`][legacy] module remains available. No instruction semantics change.

## Using a concrete type

```lean
import Silmaril.Numeric.Ieee754.Thms

open Silmaril.Numeric.Ieee754

example : (1.00048828125000000001 : Binary16).bits = 0x3C01#_ := by decide +kernel
example : Binary.divWith .towardNegative (1 : Binary32) 3 =
    ⟨⟨0x3EAAAAAA#_⟩, { inexact := true }⟩ := by decide +kernel
example (x y : Binary32) : (Binary.mulWith .nearestTiesToEven (- -x) y).value = x * y := by
  simp
```

`#_` takes the width from the format. The first input is just above the
midpoint between 1 and its binary16 successor. Rounding it to binary64 first
would give the midpoint, which rounds to 1 in binary16.

- `OfNat` rounds the integer. `OfScientific` constructs Lean's exact rational
  mantissa times a signed power of ten, then rounds once to the target.
  The Boolean in `OfScientific` means a negative **exponent**. Unary minus
  flips the result's sign bit, preserving negative zero and NaN payloads.
  For directed rounding of a negative decimal use, for example,
  `(Binary.ofScientificWith .towardNegative true 1 true 1 : Result Binary16)`.
  Negating a positive round-down would reverse the bound.
- `+`, `-`, `*`, `/`, `Binary.fma`, `Binary.sqrt` and `Binary.convert` return
  just the value, rounded to nearest with ties to even. Use `addWith`,
  `subWith`, `mulWith`, `divWith`, `fmaWith`, `sqrtWith` or `convertWith`
  for a `Result` with a `value` and per-operation `flags`.
- Each accepts `.nearestTiesToEven`, `.towardZero`, `.towardPositive` and
  `.towardNegative` (required for binary arithmetic by [IEEE 754-2019][ieee]
  §4.3), plus `.nearestTiesToAway` (optional for binary). The flags
  `invalidOperation`, `divisionByZero`, `overflow`, `underflow` and `inexact`
  describe delivery in the selected direction. Subnormals are gradual,
  tininess is detected after rounding and arithmetic NaNs are positive
  canonical quiet NaNs. No traps or sticky state are implicit. Use
  [`Result.bind`][env] to accumulate flags. E5M2 overflow can produce infinity.
- `=` and `==` compare bits. `Binary.equal` compares numeric values, identifies
  the two zeros and returns false on any NaN. It discards comparison flags.
  Use `Binary.compareOp false x y` for the quiet comparison with flags.
  Pass `true` for a signaling comparison. Both return `none` on NaNs.

### Fused arithmetic, square root and conversion

- `Binary.fma x y z` rounds the exact product plus the addend once. In
  binary16, `(1 + 2⁻¹⁰) × (1 − 2⁻¹⁰) − 1` gives the exact subnormal
  `−2⁻²⁰` with no flags. Separate operations round the product to 1.
  The §7.2 choice for `∞ × 0 + qNaN` is to signal invalid, as in RISC-V.
  The [x86 SSE profile][isa] instead propagates the quiet addend without invalid.
- `Binary.sqrt` uses [`Std.sqrtQ`][sqrt]. It finds the two candidates using
  integer square root and compares squares to round the real root. It keeps
  the sign of zero. Negative nonzero inputs, including negative infinity,
  return a quiet NaN with invalid.
- The result type of `Binary.convert` selects the destination. Conversion
  rounds directly from the decoded source and preserves signed zeros.
  All three operations signal invalid on signaling NaNs. Conversion discards
  NaN sign and payload even when the formats coincide. Use `ofFields` and
  `fields` for lossless repacking in the same format.

### Rounding directly to a destination

`addTo`, `subTo`, `mulTo`, `divTo`, `fmaTo` and `sqrtTo` take a destination
first and an optional direction last. They return a flagged `Result` and
default to ties-to-even. Each operand can have its own binary format.
A source literal has already been rounded to its own type. The operation
uses those decoded values exactly and rounds only at the destination.
It retains the same exceptional rules as the same-format operations,
including invalid for `∞ × 0 + qNaN`. The quiet NaN pattern, overflow
threshold and tininess test belong to the destination.

```lean
import Silmaril.Numeric.Ieee754.Thms

open Silmaril.Numeric.Ieee754

example : Binary.addTo .binary16 (⟨0x3F801000#_⟩ : Binary32) (⟨0x30800000#_⟩ : Binary32) =
    ⟨⟨0x3C01#_⟩, { inexact := true }⟩ := by decide +kernel
example (x y : Binary32) : (Binary.mulTo .binary32 x y).value = x * y := by simp
```

The first sum is `1 + 2⁻¹¹ + 2⁻³⁰`. Adding in binary32 and then converting
to binary16 gives `0x3C00` because the first rounding loses the increment
above the midpoint. Each `*To_spec` proves delivery to the destination.
When all formats coincide, `*To_same` simplifies the complete result
to the existing `*With` form.

### Remainder, integral rounding and exponents

- `remainderResult x y` uses the IEEE nearest-even quotient. It has no
  direction parameter. For example, the remainder of 7 divided by 2 is −1.
  A zero divisor or infinite dividend signals invalid for non-NaN operands.
- `roundToIntegralWith mode exact x` returns a float. Pass `false` for
  fixed-direction rounding (including floor, ceil and truncation) and `true`
  for roundToIntegralExact. The value is the same. Only the latter signals
  inexact when finite rounding changes the operand in the named formats.
- `ofIntWith mode n` agrees with `ofRatWith mode n`. For
  `toIntWith mode policy interval exact x`, the interval check follows
  integer rounding. An out-of-range result, infinity or NaN raises invalid
  and returns the policy's integer. The policy must respect the interval
  for `toIntWith_chaos`. On valid conversions `exact` controls inexact.
- `scaleBWith mode x n` rounds the product with the exact power `2^n`.
  `logBResult` delivers the floor binary logarithm of a nonzero finite
  magnitude in the floating format. It normalizes subnormals. Both zeros
  give −∞ and division by zero. Both infinities give +∞.
- `logBInt policy interval x` returns a flagged integer directly. The
  interval is checked on the exact exponent. Both zeros select
  `.negOverflow`, both infinities select `.posOverflow` and either NaN
  selects `.nan`. Each raises invalid. An in-range exponent has no flags
  (`logBInt_fin`). `logBInt_valid` characterizes exactly when invalid is clear.
  This policy models integer-result logB independently of
  any language's reserved sentinel values.
- `remainder`, `roundToIntegral`, `ofInt`, `toInt`, `scaleB` and `logB`
  return only the value, using ties-to-even where a direction applies.
  `toInt` still requires an invalid-result policy and destination interval.
  `abs` and `copySign` preserve signaling status and payloads bit for bit.

### Adjacent values, total order and extrema

`nextUp` and `nextDown` move one numeric step, saturating at the
corresponding infinity. From either zero they move to the least subnormal
in the requested direction. Stepping from a least subnormal toward zero
keeps its sign. `nextResult negative x` retains flags and steps down when
`negative` is true. Neither underflow nor overflow is signaled. NaNs
canonicalize and only signaling NaNs signal invalid.

`totalOrder` includes NaNs and distinguishes −0 from +0.
`totalOrderMag` compares absolute encodings. Both are non-signaling.
A negative sign reverses the ordering of the signless encodings, including
quiet/signaling NaN status and payload.

Use `Binary.extremumResult op x y` for fields and flags or
`Binary.extremum op x y` for the value. The eight §9.6 operations combine
minimum or maximum with the following rules.

- The default propagates a NaN as a positive canonical quiet NaN.
  A `Number` variant returns the numeric operand when exactly one is a NaN.
  Any signaling NaN raises invalid in both variants.
- A `Magnitude` variant selects by absolute magnitude. Equal magnitudes
  fall back to signed minimum or maximum, including −0 < +0.

```lean
import Silmaril.Numeric.Ieee754.Thms

open Silmaril.Numeric.Ieee754

example : Binary.extremum .minimumMagnitudeNumber (2 : Binary16) (-2) = -2 :=
  by decide +kernel
example : (⟨0x8001#_⟩ : Binary16).nextUp = -0 := by decide +kernel
```

## Proof boundary

For every `Std.Interchange` (at least two exponent bits and one fraction bit),
`fields_ofFields` recovers any fields that fit, and `ofFields_fields` recovers
every word. `fields_inj` reduces equality of fields to bitwise equality.
`Interchange.encode_fin_spec`
establishes these width bounds and faithful decoding for representable finite
magnitudes up to `maxFinite`. `Binary.fields_deliver` identifies all returned
fields, including the NaN pattern. `Binary.deliver_spec` proves that the
**decoded packed word and flags** satisfy `Std.Deliver` for every exact rational
outcome and direction. `fmaWith_spec` and `convertWith_spec` specialize
that law. `sqrtWith_spec` gives the same guarantee for `Std.exactSqrt`
over ℝ. The proof uses nonnegativity of decoded finite magnitudes.

`ofScientific_eq` gives the exact rational input to `ofRatWith_spec`
(`Std.RoundSpec`). `ofRatWith_bounds` proves the two directed results are
finite and bracket the signed input when `|q| ≤ maxFinite`. The specification
also covers overflow, but the finite bracketing theorem makes no such claim.
The two carrier equivalences below preserve encodings. They impose no law on
the operations of the legacy carriers.

The optional [integral proofs][integral] use [packed representability][prec]
and [integer spacing][integers]. `remainder_fin` proves the exact magnitude
fits and is at most half the divisor magnitude, with no flags and the
dividend's sign on zero. It assumes finite operands and a nonzero divisor.
`roundToIntegralWith_fin` proves the exact integer and flag mask for finite
operands when `prec ≤ emax`, as in all six named formats. These proofs
live downstream of the root header to keep imports acyclic.
`logBResult_fin` identifies delivery of `Int.log 2 m` for positive
magnitudes. Exact delivery requires a representable exponent. The model
permits custom formats with extremely narrow significands.

`finite_iff_index`, `inf_iff_index` and `isNaN_iff_index` partition
the signless encodings at `infinityIndex`. The [magnitude order][magorder]
gives `numericRank_lt_iff` for finite signed values. `nextResult_rank`
proves the step, saturation, sign and absence of flags for all non-NaNs.
`nextUp_le_of_lt` and `le_nextDown_of_lt` exclude intermediate ranks.
`orderKey_injective` gives antisymmetry with bitwise equality.
`extremumResult_std` identifies fields and flags with [Std.minMax][isa]
for signed operations, NaNs and magnitude ties. `extremumResult_magnitude`
handles unequal finite magnitudes.

### Signed scientific literals

`Binary.scientificMagnitude m s e` abbreviates Lean's rational
`OfScientific`. The law `scientificMagnitude_eq` gives the same exact
magnitude as in the [decimal API][decfp], `x = m × 10^(if s then −e else e)`.
The decimal point is absorbed into the exponent. For example, `-1.25e3`
has magnitude `125 × 10¹`. In `ofScientificWith mode neg m s e`,
`neg` selects the **value** sign. It survives even for a zero mantissa.

`ofScientific_signed` identifies the bits of a literal, with or without
unary minus, with one signed nearest-even delivery. `ofScientificWith_spec`
gives the exact `RoundSpec` and flags in every direction, even on overflow.
There is no binary64 intermediate. The in-range error laws require
`x ≤ F.fmt.maxFinite`, including equality. Write `p` for the precision
and `emin` for the minimum normal exponent.

| Law | Guarantee on signed values |
| --- | --- |
| `ofScientific_error` | The literal is finite. Below the least normal, absolute error is at most `2^(emin − p)`, half the least subnormal. Otherwise it is at most `x × 2^(-p)`. The branch depends on the exact magnitude. |
| `ofScientificWith_error` | In any direction, absolute error is at most one quantum `2^(F.fmt.grid.qexpQ x)`. |
| `ofScientificWith_bounds` | The results toward negative and positive infinity bracket the signed input, including near zero. |
| `ofScientificWith_zero` | With a zero mantissa the datum has the requested sign and no flags, in any mode. |

The generic `deliver_num_spec`, `deliver_num_error`, `deliver_num_quantum`
and `deliver_num_bounds` take a sign and any nonnegative rational magnitude.
They keep the sign in the datum even when the rational observation forgets
it. The nearest-even result and bound use [Precision][precision].
Downstream [Approx][approx] observes a packed value through its datum via
`binary_value` and relates ordered equality to `Binary.equal`. Its
[scalar literal contracts][literal] lift the specification, notation,
exactness, error bounds and directed bracket to the generic interface.

```lean
import Silmaril.Numeric.Ieee754.Thms

open Silmaril.Numeric.Ieee754

example :
    let f := Std.Interchange.binary16.fmt
    let r := Precision.nearest f true (1e-1 : ℚ)
    (-1e-1 : Binary16).datum = .fin true r ∧
      |-r - (-1e-1 : ℚ)| ≤ Precision.errorBound f (1e-1 : ℚ) :=
  Binary.ofScientific_error (F := .binary16) true 1 true 1 (by decide +kernel)
```

### Verification recipes

Use `simp` for double negation, field round trips and the `*_rne` value
projections. Use `decide +kernel` for concrete words and flags. To check a
closed [`Std.OpSpec`][nan], open the `Binary` tactic scope. `binary_verify`
rewrites with `sqrtTo_opSpec_iff` or `deliver_opSpec_iff`, then checks
equality of fields and flags in the kernel. The former eliminates the
noncomputable real square root. The latter handles any executable rational
outcome. Both require the positive canonical NaN policy and tininess after
rounding. For symbolic operands use the equivalences directly. Apply
`Std.OpSpec.mono` with a policy inclusion to obtain a weaker relation.

```lean
import Silmaril.Numeric.Ieee754.Thms

open Silmaril.Numeric.Ieee754
open scoped Silmaril.Numeric.Ieee754.Binary

example (x : Binary32) (y : Binary16) :
    (Binary.convertWith .nearestTiesToEven x : Result Binary16).value.fields = y.fields ↔
      Binary.convert x = y := by simp

example : Std.OpSpec Std.Interchange.binary32.encoding
    (Std.NaNSpec.ofFun (fun _ => Std.Interchange.binary32.encoding.defaultNaN false))
    .afterRounding .towardNegative [(2 : Binary32).fields] (Std.exactSqrt (2 : Binary32).datum)
    (⟨0x3FB504F3#_⟩ : Binary32).fields { inexact := true } := by binary_verify
```

Run the [kernel examples][tests] and the existing core examples with the pinned
toolchain from the repository root.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.BinaryExamples +Silmaril.Numeric.Ieee754.Std.KernelExamples
```

The concrete examples use `decide +kernel` with 200,000 elaboration heartbeats
and recursion depth 1,000 per command. They exercise literals and arithmetic
in all six formats, both tie parities, both exponent signs, signed zeros,
subnormals, overflow, fusion, directed irrational roots, narrowing ties,
underflow, inexact and invalid flags. These regression
budgets give no runtime or kernel instruction bound for arbitrary terms.

## Coverage matrix

### Binary operations

The first column distinguishes required operation families for supported
arithmetic formats (clause 5 of [IEEE 754-2019][ieee]) from recommended ones
(clause 9). Format, radix and language bindings affect applicability.
Binary16 interchange support alone does not require binary16 arithmetic.
BFloat16 and E5M2 use the same machinery without claiming IEEE format status.
This inventory covers the root API and reusable implementations, with no
claim of complete conformance.

| IEEE 754-2019 family | Root `Binary` today | Reusable machinery and gaps |
| --- | --- | --- |
| Required arithmetic (§5.4.1) | Add, subtract, multiply, divide, FMA and square root, same or designated destination, all directions and flags | [Exact rational outcomes][ops] and [real square root][sqrt]. Use the `*To` operations to avoid an intermediate rounding. |
| Required format and integer conversions (§§5.4, 5.8) | `convertWith` between any two binary carriers. `ofIntWith` and `toIntWith` support all directions. | Integer output is a mathematical integer with explicit interval and invalid-result policy. Machine-word adapters and cross-radix conversions remain open. |
| Required remainder and integral rounding (§§5.3.1, 5.9) | `remainderResult` and `roundToIntegralWith`, including the Exact variant | Agreement with [Std][isa] on fields and flags. [Finite exactness proofs][integral] exclude rounding a second time. |
| Required nextUp/Down, scaleB, logB (§5.3) | `nextUp`, `nextDown`, `scaleBWith`, `logBResult` and `logBInt` | [Legacy F32/F64][scalar] also provide adjacent values. The integer invalid-result policy is explicit. |
| Required sign and inspection operations, totalOrder and totalOrderMag (§§5.5, 5.7, 5.10) | Copy via `id`, negation, abs, copySign, field access, totalOrder and totalOrderMag | [Std encoding][encoding] tests NaNs and quietness. Lift ten-way class, predicates and radix from [legacy inspection][inspect] and [sign operations][scalar]. Preserve signaling encodings and payloads. |
| Required comparison predicates (§5.11) | Quiet numeric equality and quiet/signaling `compareOp` with flags | Use `Result.map` on the optional ordering for individual predicates. Equality alone discards flags. |
| Required flag operations (§5.7.4) | Explicit per-operation flags | [Environment][env] supplies raise, lower, test, save, restore and test-saved operations separately. |
| Required character conversions (§5.12) | Exact scientific literal input | [Binary64 decimal text][decimal] is separate. General decimal and hexadecimal character sequences in both directions remain open. |
| Recommended extrema (§9.6) | All eight signed and magnitude variants via `extremumResult` | [Std.minMax][isa] also has distinct x86 and 2008 rules. Those are outside the root API. |
| Recommended dynamic rounding controls (§9.3) | Explicit mode arguments only | [Environment][env] stores a direction. The scalar operators do not consult ambient state. |
| Other recommended operations (clause 9) | Open | Elementary functions including reciprocal square root, reductions, augmented arithmetic and NaN payload operations lack a general Std/Binary interface. [Libm][libm] specifies some binary64 functions. Raw bits expose payloads. |

Decimal-only operations such as quantize and sameQuantum belong with decimal
arithmetic. Language-level expression evaluation, alternate exception handling
and reproducibility rules are outside this scalar API.

### Related developments

| Area | Reusable implementation or proof | Remaining work |
| --- | --- | --- |
| Binary representations | `Binary F` with `Binary16/32/64/128`, `BFloat16`, `Float8E5M2` as definitional aliases. `Binary32.equivF32` and `Binary64.equivF64` have both inverse laws. | Use a separate carrier for explicit integer bits, as in [X87Extended80][extended]. |
| Decimal and exact numbers | [Exact dyadics and finite decimals][values] have rational and real value maps. [Decimal32/64/128][decfp] model cohorts and single rounding. [Legacy dyadic interpretation][exact] and [binary64 decimal text][decimal] are separate. | Decimal arithmetic, BID/DPD interchange codecs and cross-radix conversion laws. |
| Precision | [Packed error bound][prec] for in-range nearest-even rational conversion. For finite binary64 operands, the product is exact in binary128 and conversion back agrees with direct multiplication on bits and flags. [Legacy binary64 quantization][quant] uses an adjacent finite bracket. | Signed scientific bounds cover directed modes. Composed operations still need error propagation. The product theorem does not justify arbitrary double rounding. |
| Quantized scalars | [LowPrecision][low] has F16, BF16, E5M2, E4M3FN, both FNUZ variants and E2M1. [Casts][casts] distinguishes default overflow and finite saturation, including a missing NaN result for E2M1. [FixedPoint][fixed] covers Q-format words and rescaling. | Prove carrier and cast agreement, then add policy-specific operators for non-IEEE encodings. Block scales, packed tensors and vendor accumulation rules are separate. |
| Policies and value spaces | The `*_opSpec_iff` laws fix NaNs and tininess. [Numeric.Float][profiles] models flushing, flags and architecture choices. [CoreFloat][core] relates Lean's builtins to legacy carriers with NaN canonicalization. | Other typed policies, canonical-NaN quotient, no-NaN and finite subtypes, maps and inverse laws. Arithmetic may leave a subtype. Signaling flags and payload-sensitive policies may fail to descend to a quotient. |
| Integers | [Integers][integers] proves exact spacing, injectivity on exact inputs and the sharp nearest-even safe radius when `prec ≤ emax`. See also [legacy binary32][nat] and [JSON profiles][json]. | Connect machine-word destinations to the bounded integer results and policies. |
| Boxing | [NaNBox48][box] recovers uninterpreted 48-bit words with prefix `0x7ff9`, rejects other prefixes and proves that adding zero destroys the tag. [RV register boxing][rvbox] uses high ones. | Applications must reserve the tagged NaNs and specify any signed interpretation. Keep the RV and binary64 contracts separate. |
| x86 and x87 | [`addss_value_std`][addss] covers finite inputs with DAZ clear, FZ inactive and no exponent overflow. [X87Extended80][extended] proves lossless field and word round trips and classifies unsupported encodings. [x87 arithmetic][x87] has precision control. | Bit and flag agreement for SSE and a separate proof for the x87 hardware reading, rounding precision and faults. |
| RV, Wasm and Lean | [RV F/D][rv] uses `Profile.riscvFD`. [Wasm numerics][wasm] has functions and result relations. [Std.WasmBridge][wb] includes the SSE and RV NaN choices. [CoreBridge][cb] and [ProfileBridge][pb] give conditional value results. | Preserve RV flag updates and boxing, Wasm nondeterminism and traps. Value agreement identifying zeros does not imply bit or flag agreement. No consumer migration here. |

### First consumer proof to try

`fmaWith_riscv`, `sqrtWith_riscv` and `convertWith_riscv` identify the exact
output fields and all five flags of [`Std.Isa.riscv`][isa] in every direction.
The smallest conversion candidate is RV `FCVT.D.S` (binary32 to binary64).
The [legacy widening proof][widen] preserves rational value but identifies the
zeros and gives no flag law. First prove equality of the raw word and
`ofFlags` result with [`Ieee.fpConvert`][rv] and the [LPS `fpConvert`][lps]
actually called by [`Sem`][rvbox], including both zeros, subnormals,
infinities and signaling NaNs. Then carry the equality through `resolveRm`,
`fread` (including malformed boxes), `accrue` and `fwrite`. No interpreter
has been switched.

## Next stages in dependency order

1. Extend the packing interface with equivalences to the low-precision
   carriers. Measure cold kernel checks separately from
   compiled execution. Keep the example budgets above when adding extremal
   binary128 inputs, long literals and nested operations. Prove any faster
   evaluator agrees on fields **and** flags before using it in a tactic.
2. Extend the relation to other tininess, flushing and NaN
   policies. Extend directed bounds to signed arithmetic and infinity cases.
3. Prove quotient and subtype maps under explicit preservation hypotheses.
   Connect signed finite values through rationals to the exact-number APIs.
4. Extend the format family for saturation and finite-only formats. Keep
   decimal cohort rules explicit when connecting decimal arithmetic to
   interchange encodings and binary conversion.
5. Migrate one consumer operation per proof. Alongside RV widening, candidates
   include ADDSS under the existing hypotheses, Wasm by relation inclusion
   and x87 with explicit precision and exceptional encodings.
   Retain compatibility entry points until each observation agrees.

[defs]: ../../../../Silmaril/Numeric/Ieee754/Defs.lean
[thms]: ../../../../Silmaril/Numeric/Ieee754/Thms.lean
[tests]: ../../../../Silmaril/Numeric/Ieee754/BinaryExamples.lean
[legacy]: ../../../../Silmaril/Numeric/Ieee754.lean
[std]: ../../../Ieee754Std.md
[literal]: ../../../../Silmaril/Numeric/Approx/Literal/Scalar/Thms.lean
[approx]: ../../../../Silmaril/Numeric/Approx/Formats/Thms.lean
[magorder]: ../../../../Silmaril/Numeric/Ieee754/BinaryMagnitudeOrder.lean
[integral]: ../../../../Silmaril/Numeric/Ieee754/Integral/Thms.lean
[ops]: ../../../../Silmaril/Numeric/Ieee754/Std/Ops.lean
[sqrt]: ../../../../Silmaril/Numeric/Ieee754/Std/Sqrt.lean
[encoding]: ../../../../Silmaril/Numeric/Ieee754/Std/Encoding.lean
[isa]: ../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean
[env]: ../../../../Silmaril/Numeric/Ieee754/Environment.lean
[scalar]: ../../../../Silmaril/Numeric/Ieee754/Operations.lean
[inspect]: ../../../../Silmaril/Numeric/Ieee754/Inspection.lean
[widen]: ../../../../Silmaril/Numeric/Ieee754/ConversionCorrectness.lean
[lps]: ../../../../Silmaril/RiscV/LPS/Fpu.lean
[libm]: ../../numerics/libm.md
[values]: ../../../../Silmaril/Numeric/Exact/Thms.lean
[decfp]: ../../numerics/ieee754-decimal.md
[precision]: ../../../../Silmaril/Numeric/Ieee754/Precision/Thms.lean
[prec]: ../../../../Silmaril/Numeric/Ieee754/Precision/Binary/Thms.lean
[fixed]: ../../numerics/fixed-point.md
[integers]: ../../../../Silmaril/Numeric/Ieee754/Integers/Thms.lean
[box]: ../../../../Silmaril/Numeric/Ieee754/NaNBox48/Thms.lean
[extended]: ../../../../Silmaril/Numeric/Ieee754/X87Extended80/Thms.lean
[exact]: ../../../../Silmaril/Numeric/Ieee754/Exact.lean
[decimal]: ../../../../Silmaril/Numeric/Ieee754/DecimalRepr.lean
[quant]: ../../../../Silmaril/Numeric/Ieee754/Quantization/Thms.lean
[low]: ../../../../Silmaril/Numeric/LowPrecision/Formats.lean
[casts]: ../../../../Silmaril/Numeric/LowPrecision/Casts.lean
[nan]: ../../../../Silmaril/Numeric/Ieee754/Std/NaN.lean
[profiles]: ../../../../Silmaril/Numeric/Float.lean
[core]: ../../../../Silmaril/Numeric/Ieee754/CoreFloat.lean
[nat]: ../../../../Silmaril/Numeric/Ieee754/NatConversion.lean
[json]: ../../../../Silmaril/Formats/JsonNumbers/Thms.lean
[rvbox]: ../../../../Silmaril/RiscV/LPS/Sem.lean
[addss]: ../../../../Silmaril/Machine/ArchFragment/X86/Thms.lean
[x87]: ../../../../Silmaril/X86/Features/Ext/X87/Arith.lean
[rv]: ../../../../Silmaril/RiscV/LPS/FpuIeee.lean
[wasm]: ../../../../Silmaril/Wasm/Numerics/Float.lean
[wb]: ../../../../Silmaril/Numeric/Ieee754/Std/WasmBridge.lean
[cb]: ../../../../Silmaril/Numeric/Ieee754/Std/CoreBridge.lean
[pb]: ../../../../Silmaril/Numeric/Ieee754/Std/ProfileBridge.lean
[ieee]: https://standards.ieee.org/ieee/754/6210/
