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
  `(Binary.ofRatWith .towardNegative (-0.1) : Result Binary16)`.
  Negating a positive round-down would reverse the bound.
- `+`, `-`, `*`, `/` round to nearest with ties to even. The corresponding
  `addWith`, `subWith`, `mulWith`, `divWith` take any of the five
  `RoundingMode` values. Each returns `Result` with a `value` and per-operation
  `flags`. Subnormals are gradual, tininess is detected after rounding and
  arithmetic NaNs are positive canonical quiet NaNs. No traps or sticky state
  are implicit. E5M2 uses IEEE-style overflow, including infinity.
- `=` and `==` compare bits. `Binary.equal` compares numeric values, identifies
  the two zeros and returns false on any NaN. It discards comparison flags.
  Use `Std.compareOp` on the decoded data when those flags matter.

## Proof boundary

For every `Std.Interchange` (at least two exponent bits and one fraction bit),
`fields_pack` recovers any fields that fit. `Interchange.encode_fin_spec`
establishes these width bounds and faithful decoding for representable finite
magnitudes up to `maxFinite`. `Binary.fields_deliver` identifies all returned
fields, including the NaN pattern. `Binary.deliver_spec` proves that the
**decoded packed word and flags** satisfy `Std.Deliver` for every exact rational
outcome and direction. The four arithmetic definitions supply the corresponding
`Std.exact*` outcome directly. Their `*_rne` lemmas and double negation are
simp rules.

`ofScientific_eq` gives the exact rational input to `ofRatWith_spec`
(`Std.RoundSpec`). `ofRatWith_bounds` proves the two directed results are
finite and bracket the signed input when `|q| ≤ maxFinite`. The specification
also covers overflow, but the finite bracketing theorem makes no such claim.
The two carrier equivalences below preserve encodings. They impose no law on
the operations of the legacy carriers.

Run the [kernel examples][tests] and the existing core examples with the pinned
toolchain from the repository root.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.BinaryExamples +Silmaril.Numeric.Ieee754.Std.KernelExamples
```

The concrete examples use `decide +kernel` with 200,000 elaboration heartbeats
and recursion depth 1,000 per command. They exercise literals and arithmetic
in all six formats, both tie parities, both exponent signs, signed zeros,
subnormals, overflow, inexact and invalid flags. These regression
budgets give no runtime or kernel instruction bound for arbitrary terms.

## Coverage matrix

| Area | Reusable implementation or proof | Remaining work |
| --- | --- | --- |
| Binary representations | `Binary F` with `Binary16/32/64/128`, `BFloat16`, `Float8E5M2` as definitional aliases. `Binary32.equivF32` and `Binary64.equivF64` have both inverse laws. | Extended formats with explicit integer bits and different special encodings need separate carriers. |
| Decimal and exact numbers | [Dyadic interpretation][exact], [binary64 decimal text][decimal] and [binary64 quantization error][quant] within an adjacent finite bracket. `Std.RoundSpec` works over ordered fields with floor, including the reals. | Decimal32/64/128 arithmetic, cohorts and interchange codecs. Connect the separate exact dyadic/decimal development to rational and real values. No general equality to the older binary64 rounder here. |
| Quantized scalars | [LowPrecision][low] has F16, BF16, E5M2, E4M3FN, both FNUZ variants and E2M1. [Casts][casts] distinguishes default overflow and finite saturation, including a missing NaN result for E2M1. | Prove carrier and cast agreement, then add policy-specific operators for non-IEEE encodings. Block scales, packed tensors and vendor accumulation rules are separate. |
| Operations | The new operators cover sign change and four binary operations. [Std][std] also has FMA, sqrt, remainder, comparisons, min/max variants and conversions. | Typed wrappers and proofs for those operations, adjacent values, ordering, classification, exponent and sign operations, strings and the remaining applicable IEEE functions. No complete conformance claim. |
| Policies and value spaces | [Std.NaN][nan] gives relational `OpSpec` and policy inclusion. [Numeric.Float][profiles] models flushing, flags and architecture choices. [CoreFloat][core] relates Lean's builtins to legacy carriers with NaN canonicalization. | Typed relational lifting, canonical-NaN quotient, no-NaN and finite subtypes, maps and inverse laws. Arithmetic may leave a subtype. Signaling flags and payload-sensitive policies may fail to descend to a quotient. |
| Integers and boxing | [`nat32_toRat`][nat] assumes `n < 2^24`. [JSON integer profiles][json] distinguish the safe range from exact representability. [RV register boxing][rvbox] inserts high ones and checks them on reads. | Generic precision/range proofs and a tagged binary64 quiet-NaN codec for 48-bit integers. RV single-in-double boxing has a different contract. |
| x86 and x87 | [`addss_value_std`][addss] covers finite inputs with DAZ clear, FZ inactive and no exponent overflow. [x87 arithmetic][x87] has its own significand, precision control and unsupported encodings. | Bit and flag agreement for SSE and a separate proof for the x87 hardware reading, rounding precision and faults. |
| RV, Wasm and Lean | [RV F/D][rv] uses `Profile.riscvFD`. [Wasm numerics][wasm] has functions and result relations. [Std.WasmBridge][wb] includes the SSE and RV NaN choices. [CoreBridge][cb] and [ProfileBridge][pb] give conditional value results. | Preserve RV flag updates and boxing, Wasm nondeterminism and traps. Value agreement identifying zeros does not imply bit or flag agreement. No consumer migration here. |

## Next stages in dependency order

1. Extend the packing interface with the reverse word round trip and equivalences
   to the low-precision carriers. Measure cold kernel checks separately from
   compiled execution. Keep the example budgets above when adding extremal
   binary128 inputs, long literals and nested operations. Prove any faster
   evaluator agrees on fields **and** flags before using it in a tactic.
2. Lift `Std.OpSpec` to typed results with explicit tininess, flushing and NaN
   policies. Prove inclusion of deterministic outcomes. Extend directed bounds
   to signed arithmetic and document infinity cases. Add the remaining operations
   against a clause-by-clause [IEEE 754-2019][ieee] checklist, separating required
   and recommended functions.
3. Prove quotient and subtype maps under explicit preservation hypotheses.
   Connect signed finite values through rationals to the exact-number APIs.
   Prove integer exactness, injectivity and safe limits separately. For 48-bit
   boxing specify signedness, reserved tags, payload recovery and malformed
   inputs, and prove disjointness from admitted numeric encodings.
4. Extend the format family for saturation and finite-only formats. For decimal
   interchange specify radix, quantum, cohorts and BID/DPD encoding before
   reusing any binary rounding results.
5. Migrate one consumer operation per proof. Start with the existing ADDSS
   hypotheses, then RV F/D with register and status updates, Wasm by relation
   inclusion, and x87 with explicit precision and exceptional encodings.
   Retain compatibility entry points until each observation agrees.

[defs]: ../../../../Silmaril/Numeric/Ieee754/Defs.lean
[thms]: ../../../../Silmaril/Numeric/Ieee754/Thms.lean
[tests]: ../../../../Silmaril/Numeric/Ieee754/BinaryExamples.lean
[legacy]: ../../../../Silmaril/Numeric/Ieee754.lean
[std]: ../../../Ieee754Std.md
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
