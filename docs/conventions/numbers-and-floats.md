# Numbers, Integers, and Floating Point

Back to [Silmaril Conventions](README.md).

## 1. Scope and status

This convention governs how to represent numeric source spellings, exact mathematical values,
fixed-width integers with explicit overflow/conversion policies, and IEEE 754 / low-precision
floating-point representations and operations in Silmaril.

- **Core rule:** keep **four layers strictly separate** — (1) source spelling / CST, (2) exact
  mathematical value, (3) bounded integer storage & overflow/conversion policy, and (4)
  floating-point bit representation vs. rounding, conversion, exception flags, and ISA policy.
  Never parse source text directly into Lean's opaque host `Float`, and never silently round or
  wrap during lexing or parsing.
- **Out of scope here:** full TestFloat/x86 hardware validation logs live in
  [`docs/Ieee754Std.md`](../Ieee754Std.md); libm ULP-bound specifications live in
  [`docs/projects/numerics/libm.md`](../projects/numerics/libm.md); civil-date and duration arithmetic live in
  [`docs/projects/numerics/datetime-architecture.md`](../projects/numerics/datetime-architecture.md) and
  [`docs/projects/numerics/durations.md`](../projects/numerics/durations.md).
- **Provenance:** Kernel-proved theorems on `main` are distinguished explicitly from executable
  TestFloat/bridge differential checks (`Std.Bridge`, `Std.BridgeTests`) and from open gaps in
  Section 6.

## 2. Recommended default

1. **Numeric tokens / source CSTs:** keep the verbatim spelling (or checked component CST) at the
   lexical layer — for RFC 8259 JSON number lexemes, use `Silmaril.Formats.JsonNumbers.Token`
   ([`Silmaril/Formats/JsonNumbers/Token/Defs.lean`](../../Silmaril/Formats/JsonNumbers/Token/Defs.lean),
   [`Thms.lean`](../../Silmaril/Formats/JsonNumbers/Token/Thms.lean)) — and lower to an exact
   decimal or rational (`Silmaril.Formats.JsonWire.Decimal` in
   [`Silmaril/Formats/JsonWire/Ast/Defs.lean`](../../Silmaril/Formats/JsonWire/Ast/Defs.lean), or
   `Silmaril.Numeric.DecimalText.Finite` / `Value` in
   [`Silmaril/Numeric/DecimalText.lean`](../../Silmaril/Numeric/DecimalText.lean)) before applying
   any target rounding or range policy.
2. **Exact mathematical values:** use `Nat`, `Int`, or Mathlib `ℚ` (for exact binary/dyadic
   intermediates before destination rounding, `Silmaril.Numeric.Ieee754.Conformance.dyadic` /
   `value?` in [`Silmaril/Numeric/Ieee754/Exact.lean`](../../Silmaril/Numeric/Ieee754/Exact.lean)
   or `Silmaril.Numeric.Ieee754.Std.Exact ℚ` in
   [`Silmaril/Numeric/Ieee754/Std/Format.lean`](../../Silmaril/Numeric/Ieee754/Std/Format.lean)).
3. **Bounded integers at numeric/FP boundaries:** `Silmaril.Numeric.Integer format` with explicit
   `IntFormat` (`u1`..`i64`) and explicit construction/conversion policy (`ofInt?`,
   `ofIntWrapping`, `ofIntSaturating`, `fromFloat?`, `fromFloatSaturating` in
   [`Silmaril/Numeric/Integer.lean`](../../Silmaril/Numeric/Integer.lean)).
4. **IEEE 754-2019 specifications, flags, NaN policies, and multi-ISA proofs:**
   `Silmaril.Numeric.Ieee754.Std`
   ([`Silmaril/Numeric/Ieee754/Std/Defs.lean`](../../Silmaril/Numeric/Ieee754/Std/Defs.lean),
   [`Thms.lean`](../../Silmaril/Numeric/Ieee754/Std/Thms.lean); guide in
   [`docs/Ieee754Std.md`](../Ieee754Std.md)).

## 3. Decision matrix (alternatives and when to choose which)

| Layer / need | Choice | Header import | Key guarantee / trade-off |
| --- | --- | --- | --- |
| Checked RFC 8259 number-token CST (whole byte lexeme) | `Formats.JsonNumbers.Token.{parse?,render,toDecimal,denote}` | `Silmaril.Formats.JsonNumbers.Token.Thms` | Retains every RFC §6 spelling field (sign, integer/fraction digits, exponent marker case, sign, leading zeros); exact round-trip (`render_parse`, `parse_render`); lowers to `JsonWire.Decimal` without expanding `10^e`. |
| Verbatim numeric lexeme / CST (format-specific spans, radices, suffixes) | `JsonWire.Cst`, `JsonDemo.Value.number`, `Languages.Rust.LiteralKind` | `Silmaril.Formats.JsonWire.Defs`, `JsonDemo.Defs`, `Languages.Rust.Token.Defs` | Zero loss of source spelling; rounding/overflow policy is deferred to semantics. |
| Exact decimal text parsing retaining `-0` and `±inf`/`nan` | `Numeric.DecimalText.{Finite,Value,parse}` | `Silmaril.Numeric.DecimalTextProperties` | Exact `ℚ` magnitude + separate `negative : Bool`; no binary FP dependency. |
| JSON numeric subset / profile languages | `Formats.JsonNumbers.{rfc,integerToken,integralNumber,boundedInteger,int64,uint64,safeInteger,binary64Integer}` | `Silmaril.Formats.JsonNumbers.Thms` | Explicitly separates lexical integer form from exact integer value and binary64 exactness. |
| Fixed-width integer storage & float↔int boundary | `Numeric.Integer`, `IntFormat` | `Silmaril.Numeric.Integer`, `Silmaril.Numeric.Integer.Conversion` | Lossless `BitVec` storage; separates checked (`ofInt?`/`fromFloat?`), wrapping (`ofIntWrapping`), and saturating (`ofIntSaturating`/`fromFloatSaturating`); direct integer→float rounding. |
| **Default** IEEE 754-2019 core (specs, flags, NaN lattice, ISA/chaos variants) | `Ieee754.Std.{BinFormat,Grid,Deliver,OpSpec,NaNSpec,Isa,Chaos}` | `Silmaril.Numeric.Ieee754.Std.Thms` | Covers binary16/32/64/128, bfloat16, x87 80-bit & precision-control formats; 5 rounding modes, exact flags, tininess parameter, NaN-policy lattice, proved `deliver_iff` and `runOp_spec_iff`. |
| Lightweight value-only binary32/64 interchange bits & binary64 decimal repr | `Ieee754.{F32,F64,RoundingMode}`, `Ieee754.Decimal.{shortest,repr}` | `Silmaril.Numeric.Ieee754.Operations`, `Silmaril.Numeric.Ieee754.DecimalRepr`, `DecimalShortest` | Lossless raw bit wrappers (`F32`/`F64`); no flags or NaN payload propagation (canonical positive qNaN). For **binary64 only**, distinguishes two separate proofs: (1) significant-digit minimality (1–17 trimmed digits) of `shortest` over positive `Decimal.Number`s in `roundingInterval bits`, proved only for positive finite `bits` (`0 < bits.toNat ≤ 0x7fefffffffffffff` — not `±0`, negative encodings, `±inf`, NaN, binary32, or `repr` character length); (2) bit-for-bit `parseBinary64 ∘ repr` round-trip for every non-NaN binary64 `UInt64`, canonicalizing NaNs to `0x7ff8000000000000` (see Section 4.3). |
| Architecture FPU profiles (x86 SSE / RISC-V / AArch64, DAZ/FTZ) | `Numeric.Float.Profile` / `Ops` / `Instances` | `Silmaril.Numeric.Float.Profile`, `Silmaril.Numeric.Ieee754.Std.ProfileBridge` | Models input/output subnormal flushing, per-instruction FMA/minMax/intOverflow rules. Linked to `Std` via `ProfileBridge` (see scope limits in Section 4.4). |
| Low-precision GPU/ML scalars (FP16, BF16, FP8, FP4) & bitcasts | `Numeric.Scalar`, `FloatFormat`, `ArithmeticFormat` | `Silmaril.Numeric.Scalar`, `Silmaril.Numeric.ScalarInt` | Separates storage format from computation precision and `bitcast` from numeric `cast?`; FP4 has no NaN so NaN-producing ops return `none`. |
| Elementary transcendental functions (`sin`, `cos`, `exp`, …) | `Numeric.Libm` specification lattice | `Silmaril.Numeric.Libm.Lattice.Thms` | Special cases, ULP error bounds, and correct-rounding specs over IEEE 754 + Mathlib `ℝ` (see [`docs/projects/numerics/libm.md`](../projects/numerics/libm.md)). |

## 4. Canonical relationships, invariants, and laws

### 4.1 Spelling / CST vs. exact value

Never collapse lexical spelling into numeric equality:

- **Checked RFC 8259 number-token CST vs. exact decimal vs. rational value**
  ([`Silmaril/Formats/JsonNumbers/Token/Defs.lean`](../../Silmaril/Formats/JsonNumbers/Token/Defs.lean),
  [`Thms.lean`](../../Silmaril/Formats/JsonNumbers/Token/Thms.lean),
  [`Checks.lean`](../../Silmaril/Formats/JsonNumbers/Token/Checks.lean)):
  `JsonNumbers.Token.parse?` consumes the **entire** byte list (surrounding whitespace and
  delimiters belong to the enclosing JSON parser), accepting exactly `JsonNumbers.rfc`
  (`parse_isSome_iff`) and agreeing with `JsonWire.Internal.decimal?` on UTF-8 encodings
  (`parse_isSome_iff_decimal`). Every spelling detail survives (`render_parse`, `parse_render`,
  `render_injective`), so `"1"` ≠ `"1.0e0"` and `"0"` ≠ `"-0"` as CSTs while `denote` identifies
  their `ℚ` values (`denote_parse`). Crucially, `Token.toDecimal` lowers to `JsonWire.Decimal`
  **without expanding powers of ten**, so resource-bounded clients can inspect huge exponents
  (such as `1e99999999999999999999`) before evaluating `denote : ℚ`.
- **Trailing zeros and sign of zero in exact decimals:** `JsonWire.Decimal` stores
  `negative : Bool`, `coefficient : Nat`, and `exponent : Int`, so `1.0` and `1` (or `-0` and `0`)
  are structurally distinct (`DecidableEq` is structural, not mathematical equality), while
  `JsonWire.parse_encode` ([`Silmaril/Formats/JsonWire/Encoding/Thms.lean`](../../Silmaril/Formats/JsonWire/Encoding/Thms.lean))
  recovers the exact ordered tree and `Decimal` fields.
- **Lexical form vs. mathematical value vs. binary64 exactness**
  ([`Silmaril/Formats/JsonNumbers/Defs.lean`](../../Silmaril/Formats/JsonNumbers/Defs.lean),
  [`Thms.lean`](../../Silmaril/Formats/JsonNumbers/Thms.lean)):
  Silmaril proves the strict inclusions and incomparabilities with concrete kernel-checked
  witnesses:
  - `integerToken ≤ integralNumber ≤ rfc ≤ withPythonInfinity ≤ withPythonNonFinite`, all strict:
    `"1.0"` is in `integralNumber` (exact rational value `1`) but not `integerToken`
    (`integralNumber_not_le_integerToken`); `"1.5"` separates `rfc` from `integralNumber`
    (`rfc_not_le_integralNumber`); `"Infinity"` and `"NaN"` are not JSON
    (`withPythonInfinity_not_le_rfc`, `withPythonNonFinite_not_le_withPythonInfinity`).
  - `boundedInteger` constrains **both** lexical form (`integerToken`) and value range: `"1.0e0"`
    has value `1` but is not in `int64` or `uint64`, whereas `"-0"` is in `uint64` because its
    lexical form is `integerToken` and its value is `0`.
  - `binary64Integer` (`IsBinary64Integer`: `m · 2^e` with `m < 2^53`, `e ≤ 971`) is **not** a
    contiguous interval and is **incomparable** with `int64` and `uint64`:
    `2^53` is in `binary64Integer \ safeInteger` (`binary64Integer_not_le_safeInteger`),
    `2^53 + 1` is in `int64 \ binary64Integer` (`int64_not_le_binary64Integer`), and
    `2^64` is in `binary64Integer \ uint64` (`binary64Integer_not_le_uint64`).
- **Exact intermediate arithmetic:** `Ieee754.Conformance.value?_addExact`
  ([`Silmaril/Numeric/Ieee754/Exact.lean`](../../Silmaril/Numeric/Ieee754/Exact.lean)) proves
  `addExact` computes exact rational addition without discarding low significand bits, so FMA
  computes exact `x * y + z` before its single destination rounding (IEEE 754-2019 §5.4.1).

### 4.2 Bounded integer semantics, overflow, and float↔integer conversions

- **Three explicit integer policies**
  ([`Silmaril/Numeric/Integer.lean`](../../Silmaril/Numeric/Integer.lean),
  [`Conversion.lean`](../../Silmaril/Numeric/Integer/Conversion.lean)):
  1. `Integer.ofInt?` — checked (`Option`); preserves exact `n` iff `minValue ≤ n ≤ maxValue`
     (`ofInt?_value`, `ofInt?_bounds`).
  2. `Integer.ofIntWrapping` — explicit modular two's-complement wrap (`BitVec.ofInt`).
  3. `Integer.ofIntSaturating` — clamps to `[minValue, maxValue]`; agrees with `ofInt?` whenever
     `ofInt?` succeeds (`ofIntSaturating_agrees`).
- **Float-to-integer rounds *before* checking bounds** (IEEE 754-2019 §5.8):
  - `Integer.fromFloat?` / `F32.toInteger?` / `F64.toInteger?` reject NaN, ±∞, and out-of-range
    rounded values; there is **no** implicit modular wrapping of out-of-range floats.
  - `Integer.fromFloatSaturating` / `F32.toIntegerSaturating` / `F64.toIntegerSaturating` map NaN
    to `0` and clamp ±∞/overflow; `fromFloatSaturating_agrees` proves exact agreement on the
    successful domain of `fromFloat?`.
  - ISA-specific invalid float→int results (`IntOverflowPolicy.x86Indefinite`, `riscvSaturate`,
    `saturateNaNZero`) are parameterized in
    [`Silmaril/Numeric/Ieee754/Std/Ops.lean`](../../Silmaril/Numeric/Ieee754/Std/Ops.lean) and
    bounded by `Std.ToIntChaos`.
- **Integer-to-float avoids double rounding:** `Integer.toF32`, `Integer.toF64`, and
  `Arithmetic.ofInt` ([`Silmaril/Numeric/ScalarInt.lean`](../../Silmaril/Numeric/ScalarInt.lean))
  unpack the exact integer (`Integer.unpack` / `Rounding.ofInt`, `value?_ofInt`) and round once
  directly into the destination format — never through an intermediate floating format.
- **Bit reinterpretation vs. numeric cast:** in `Numeric.Scalar`
  ([`Silmaril/Numeric/Scalar.lean`](../../Silmaril/Numeric/Scalar.lean)), `bitcast` /
  `bitcastToInteger` / `bitcastFromInteger` preserve raw bits (including NaN payloads and equally
  wide FP16/BF16 distinctions), whereas `cast?` performs a numeric conversion that canonicalizes
  NaNs.

### 4.3 Signed zero and exceptional values (infinities, NaNs, tininess, chaos)

- **Bit equality vs. IEEE numeric equality:** on `F32` and `F64`
  ([`Silmaril/Numeric/Ieee754.lean`](../../Silmaril/Numeric/Ieee754.lean)), `=` and `==` compare
  **raw interchange bits** (distinguishing `+0` from `-0`, and distinct NaN payloads), while
  `F32.equal` and `F64.equal` implement IEEE numeric equality (`+0` equals `-0`; `NaN` equals
  nothing).
- **Signed zero is a separate proof obligation from rational value:**
  `Ieee754.Conformance.value?` maps both `.zero .positive` and `.zero .negative` to `some 0`
  (`value?_zero`). The sign of an exact zero sum follows IEEE 754-2019 §6.3 (`Std.sumZeroSign`:
  `(-0) + (+0)` yields `-0` iff rounding is `.towardNegative`). In `Ieee754.Operations`, `minimum`
  and `maximum` propagate NaNs while `minimumNumber` and `maximumNumber` prefer numbers over NaNs;
  both order `-0 < +0`.
- **Binary64 decimal significant-digit minimality vs. full `repr` round-trip (keep the two
  theorems separate):**
  - *Minimality* (`Ieee754.Decimal.shortest_global_minimum`, `shortest_significantDigits_minimal`,
    `shortest_normalized_minimal` in
    [`Silmaril/Numeric/Ieee754/DecimalShortest.lean`](../../Silmaril/Numeric/Ieee754/DecimalShortest.lean)):
    proved for **positive finite binary64 encodings** (`bits : UInt64`, `0 < bits.toNat`,
    `bits.toNat ≤ 0x7fefffffffffffff`). It proves `1 ≤ (shortest bits).significantDigits ≤ 17` and
    `(shortest bits).significantDigits ≤ number.significantDigits` for every positive
    `number : Decimal.Number` (`0 < number.coefficient`) accepted by
    `(roundingInterval bits).accepts number.value = true` (after trimming trailing zeros via
    `Number.normalize`). It does **not** cover binary32, `±0`, negative encodings directly (`repr`
    strips the sign bit before calling `shortest`), `±inf`, or NaNs, and it minimizes significant
    decimal digits of `Decimal.Number` rather than rendered character length or arbitrary string
    spellings under `repr`'s CPython-style `layout`.
  - *Round-trip* (`Decimal.parseBinary64_repr`, `parseBinary64_repr_of_notNaN`,
    `parse_signed_zero`, `parse_signed_infinity` in
    [`Silmaril/Numeric/Ieee754/DecimalRepr.lean`](../../Silmaril/Numeric/Ieee754/DecimalRepr.lean);
    and `shortest_normalized_roundtrips` for positive finite values via
    `RationalRounding.roundPositive`): proved for **all** `UInt64` binary64 encodings. Every
    non-NaN encoding (`(F64.ofBits bits).isNaN = false`, including negative finite values, `±0`
    rendered as `"0.0"`/`"-0.0"`, and `±inf` rendered as `"inf"`/`"-inf"`) round-trips bit-for-bit
    (`parseBinary64 (repr bits) = some bits`), while every NaN renders to `"nan"` (`repr_of_isNaN`)
    and parses to canonical quiet NaN `0x7ff8000000000000`.
- **NaN-policy lattice and monotonicity**
  ([`Silmaril/Numeric/Ieee754/Std/NaN.lean`](../../Silmaril/Numeric/Ieee754/Std/NaN.lean),
  [`Isa.lean`](../../Silmaril/Numeric/Ieee754/Std/Isa.lean),
  [`WasmBridge.lean`](../../Silmaril/Numeric/Ieee754/Std/WasmBridge.lean)):
  `NaNSpec` is a complete lattice ordered by inclusion (smaller = more exact):
  - Proved inclusions: `ofFun x86SSE ≤ propagating ≤ quietNaN ≤ anyNaN ≤ anything`,
    `ofFun x87 ≤ propagating`, `ofFun x86SSE ≤ wasm ≤ quietNaN`, `ofFun riscv ≤ wasm`.
  - Proved non-inclusions: `quietNaN_not_le_wasm`, `x86SSE_not_le_riscv`, and `riscv` is not in
    `propagating`.
  - `OpSpec.mono` transports any operation proof upward (e.g., `Isa.x86SSE_add_wasm`,
    `Isa.riscv_add_wasm`).
  - **FMA NaN subtlety:** for SoftFloat `8086-SSE` and x87, `fma(∞, 0, NaN)` injects the default
    NaN before propagation, so operand-level propagation fails (`fma_softfloat8086SSE_not_propagating`,
    `fma_x87_not_propagating` in `Std.Chaos`); use `Isa.FmaChaos` (`fma_fmaChaos`) for an
    ISA-independent bound.
- **Tininess and unknown hardware state (`Std.Ops`, `Std.Isa`, `Std.Chaos`):**
  Tininess detection (`beforeRounding` vs. `afterRounding`) is an explicit parameter of `RoundSpec`
  and `Deliver` (`Deliver.unique`, `deliver_iff` in `Std.Format`). When hardware control bits or
  implementation-defined choices are unknown, use the proved sound over-approximations in `Std`:
  `Mxcsr.Spec` / `Mxcsr.Unknown` and `X87.ReadingAny` / `X87.BinChaos`
  ([`Silmaril/Numeric/Ieee754/Std/Chaos.lean`](../../Silmaril/Numeric/Ieee754/Std/Chaos.lean);
  note `MXCSR.DE` is not modeled in `Flags`), `Isa.FmaChaos` and `Isa.MinMaxChaos`
  ([`Silmaril/Numeric/Ieee754/Std/Isa.lean`](../../Silmaril/Numeric/Ieee754/Std/Isa.lean)), and
  `Std.ToIntChaos`
  ([`Silmaril/Numeric/Ieee754/Std/Ops.lean`](../../Silmaril/Numeric/Ieee754/Std/Ops.lean)).

### 4.4 Proved bridges across Silmaril's floating-point models (and exact limits)

- **`Float.Model` / `F32` / `F64` ↔ `Std`**
  ([`Silmaril/Numeric/Ieee754/Std/CoreBridge.lean`](../../Silmaril/Numeric/Ieee754/Std/CoreBridge.lean)):
  kernel-proved `CoreBridge.value_roundUnpacked`, `Interchange.finiteValue_eq`, and
  `F32.addWith_deliver` / `subWith` / `mulWith` / `fmaWith` (and `F64`) for finite operands under
  `NoExponentOverflow`, up to rational value (identifying `±0`).
- **`Numeric.Float.Profile` ↔ `Std`**
  ([`Silmaril/Numeric/Ieee754/Std/ProfileBridge.lean`](../../Silmaril/Numeric/Ieee754/Std/ProfileBridge.lean)):
  kernel-proved NaN agreement (`x86SSE_pickNaN`, `riscvFD_pickNaN`, `x86SSE_pickNaN_wasm`) and
  non-flushing finite `add`/`sub`/`mul` value agreement under `NoExponentOverflow`, up to rational
  value (`x86SSE_add32`, `riscvFD_add32`, …).
- **Executable differential evidence (NOT kernel proofs):** division, square root, overflow,
  exception flags, `fma`, conversions, comparisons, and min/max across `Profile`/`F32`/`F64` vs.
  `Std` are checked executably against Berkeley TestFloat 3e and x86 hardware via `Std.Bridge` and
  `Std.BridgeTests` (see [`docs/Ieee754Std.md`](../Ieee754Std.md#what-is-proved-and-tested)).

## 5. Worked patterns and verification

### Grounded patterns on `main`

- **Kernel-checked `Std` arithmetic, NaN lattice, and ISA examples:** see
  [`Silmaril/Numeric/Ieee754/Std/KernelExamples.lean`](../../Silmaril/Numeric/Ieee754/Std/KernelExamples.lean)
  and [`Silmaril/Numeric/Ieee754/Std/BridgeTests.lean`](../../Silmaril/Numeric/Ieee754/Std/BridgeTests.lean).
- **Binary64 shortest decimal formatting & round-trip examples:** see
  [`Silmaril/Numeric/Ieee754/DecimalReprExamples.lean`](../../Silmaril/Numeric/Ieee754/DecimalReprExamples.lean),
  [`DecimalRoundingExamples.lean`](../../Silmaril/Numeric/Ieee754/DecimalRoundingExamples.lean), and
  [`DecimalShortestExamples.lean`](../../Silmaril/Numeric/Ieee754/DecimalShortestExamples.lean).
- **JSON number-token CST, lattice, and non-inclusion witnesses:** see
  [`Silmaril/Formats/JsonNumbers/Token/Checks.lean`](../../Silmaril/Formats/JsonNumbers/Token/Checks.lean)
  and the `Examples` section of
  [`Silmaril/Formats/JsonNumbers/Thms.lean`](../../Silmaril/Formats/JsonNumbers/Thms.lean) (all
  checked by `decide +kernel`).
- **Checked vs. saturating float→integer conversions:** use `Integer.fromFloat?` when trapping on
  NaN/overflow, or `Integer.fromFloatSaturating` when clamping, and connect them via
  `Integer.fromFloatSaturating_agrees`
  ([`Silmaril/Numeric/Integer/Conversion.lean`](../../Silmaril/Numeric/Integer/Conversion.lean)).

### Verification commands

Check the cited numeric headers, bridges, and kernel examples with the pinned toolchain (using
`+Module` targeting for individual modules):

```sh
lake build --wfail \
  +Silmaril.Numeric.DecimalTextProperties \
  +Silmaril.Numeric.Integer \
  +Silmaril.Numeric.Integer.Conversion \
  +Silmaril.Numeric.Scalar \
  +Silmaril.Numeric.ScalarInt \
  +Silmaril.Numeric.Ieee754.Exact \
  +Silmaril.Numeric.Ieee754.DecimalRepr \
  +Silmaril.Numeric.Ieee754.DecimalShortest \
  +Silmaril.Numeric.Ieee754.Std.Thms \
  +Silmaril.Numeric.Ieee754.Std.KernelExamples \
  +Silmaril.Numeric.Ieee754.Std.BridgeTests \
  +Silmaril.Formats.JsonNumbers.Thms \
  +Silmaril.Formats.JsonNumbers.Token.Thms \
  +Silmaril.Formats.JsonNumbers.Token.Checks
```

## 6. Gaps and open proposals

- **Gap — no IEEE 754 decimal floating-point formats (`decimal32`/`64`/`128`):** `Std.BinFormat`
  covers binary formats only; exact decimal arithmetic is available via `ℚ`, `DecimalText`, and
  `JsonWire.Decimal`, without IEEE decimal interchange encodings or decimal rounding cohorts.
- **Gap — partial kernel bridge coverage between older float models and `Std`:** `Std.CoreBridge`
  and `Std.ProfileBridge` do not yet have kernel proofs for flags, overflow, division, square root,
  `fma` (for `ProfileBridge`), conversions, comparisons, or min/max — those rely on executable
  TestFloat checks (`Std.Bridge`). New IEEE 754 developments should target `Ieee754.Std` directly.
- **Gap — no single shared cross-format numeric-literal CST:** RFC 8259 JSON now has a checked
  whole-lexeme number CST (`Silmaril.Formats.JsonNumbers.Token`), whereas non-JSON formats and
  languages (such as JSON5 hex/non-finite literals, `DecimalText`, C, and `Languages.Rust.Token`)
  still use format-specific numeric token types. **Proposal:** any future cross-format numeric CST
  should follow `JsonNumbers.Token`'s discipline — preserving raw spelling, sign/negative zero,
  radix, and suffix without expanding powers of ten before policy checks.
- **Gap — x86 `MXCSR.DE` (denormal-operand flag):** `Std.Flags` models the five IEEE 754 flags
  only; `MXCSR.DE` is explicitly excluded and must be treated as unknown after SSE operations
  (documented in [`Silmaril/Numeric/Ieee754/Std/Chaos.lean`](../../Silmaril/Numeric/Ieee754/Std/Chaos.lean)).
