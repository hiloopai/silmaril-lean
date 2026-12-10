# Type III unums · 2022 posits

`Silmaril.Numeric.Unum.TypeIII` interprets posit words, compares words of
equal width, and converts exactly to wider formats.
See the [definitions](../../../../Silmaril/Numeric/Unum/TypeIII/Defs.lean),
[theorem statements](../../../../Silmaril/Numeric/Unum/TypeIII/Thms.lean)
and [checked examples](../../../../Silmaril/Numeric/Unum/TypeIII/Examples.lean).

The source is the Posit Working Group's
[*Standard for Posit™ Arithmetic (2022)*](https://posithub.org/docs/posit_standard-2.pdf),
March 2, 2022, SHA-256
`ac844cb993d74af29b0fd5eed3e4e2b60240d77b3df348dec3a9574e00c0026b`.
The model uses §§2–3.3 (pp. 5–7, including Figures 1–3), §§5.1 and 5.3
(p. 9), and the widening rule in §6.1 (p. 12). This revision fixes the
exponent field at two bits for **every** precision.

## From a word to a value

Precision means storage width `n`. A `Posit n` holds a `BitVec n` and
evidence that `2 ≤ n`. Every word at such a width is valid.
Use `Posit.ofNat? n u` to check unsigned input **before** any modular
truncation. Its `none` means an invalid width or out-of-range input.
After successful construction, `p.decode : Option Dyadic` has a different
contract. Here `none` means NaR (Not a Real).

1. Read the high bit `s`. If the remaining payload is zero, the whole word
   is either the unique zero (`s = 0`) or the unique NaR (`s = 1`).
   Neither has an implicit significand. NaR has no numeric sign.
2. For a nonzero payload, count the initial run of `k` identical bits.
   A run of zeros gives regime `r = −k`, a run of ones gives `r = k − 1`.
   Skip the opposite bit that terminates the run, if present.
3. Read the next two bits as exponent `e`, padding missing bits on the
   **right** with zeros. The remaining `m = max(0, n − k − 4)` bits form
   an integer `F`. The fraction is `f = F / 2^m`. Thus a longer run
   leaves fewer fraction bits, with at most `max(0, n − 5)` available.

The decoder reads the original word on both sign branches. With
`t = 4r + e`, the positive value is `(1 + f) × 2^t` and the negative
value is `(−2 + f) × 2^(−t − 1)`. `Fields.value_eq` proves this formula
for the [canonical scaled dyadic](exact-values.md) used in the implementation.
`p.fields` exposes the raw field scan even on exceptional words. Only
`p.decode` applies the zero and NaR overrides.

| 8-bit word | Regime | Exponent | Fraction | Value |
| --- | ---: | ---: | ---: | ---: |
| `0x03` | −5 | 2 | 0 | 2⁻¹⁸ |
| `0x4d` | 0 | 1 | 5/8 | 13/4 |
| `0xb3` | −1 | 2 | 3/8 | −13/4 |
| `0x7f` | 6 | 0 | 0 | 2²⁴ |
| `0xff` | 6 | 0 | 0 | −2⁻²⁴ |

## Two comparison contracts

`p.nativeCompare q` compares the words as signed two's-complement integers
at the same precision. NaR equals itself and precedes every real posit.

The [shared approximation API](approximation-core.md) has one unordered
observation, `.nan`. The posit `GeneralView` maps NaR to that observation
and finite words to their exact reals. This choice forgets the source of
the exception. It introduces no IEEE NaN payload, signaling state, infinity
or output encoding. There is no posit `StandardNaN` instance. The separate
IEEE conversion rule in §6.5 specifies quiet NaN for NaR.

| Comparison | Native | Shared |
| --- | --- | --- |
| NaR equal to NaR | true | `OrderedEq` false |
| NaR less than zero | true | `OrderedLT` false |
| Two finite posits of equal width | signed word order | same numeric order |

`Approx.toGeneralExact (κ := ℚ) p` returns the exact rational observation.
The same instance supports `Dyadic` and `Exact.Decimal`. Each word gives
a singleton `Approx.enclose p`, including `{.nan}` for NaR.
`Approx.point p (Approx.isPoint p)` recovers that observation.

## What Lean checks

| Laws | Scope |
| --- | --- |
| `ofNat?_eq_some`, `ofNat?_eq_none`, `decode_injective`, `decode_eq_zero`, `decode_none` | Lossless unsigned input and unique decoding at a fixed precision |
| `fields_bounds`, `Fields.fraction_bounds`, `signBit_iff` | Run length, explicit fraction width, exponent below four, fraction in [0, 1), finite sign |
| `Fields.read_first`, `Fields.read_last`, `Fields.value_empty`, `magnitude_bounds` | Extreme payloads and nonzero finite magnitudes from `minPos = 2^(−4(n−2))` through `maxPos = 2^(4(n−2))` |
| `nativeCompare_finite`, `nativeCompare_nar`, `orderedLT_iff`, `orderedEq_iff` | Agreement on finite inputs and the precise exclusions for shared comparisons |
| `bits_widen`, `decode_widen`, `enclose_widen` | Appending any number of low zero bits preserves the value and enclosure, including NaR |

Unqualified laws in the table are in `Posit`. The
[proofs](../../../../Silmaril/Proofs/Numeric/Unum/TypeIII/) use induction
on the regime and order the suffix by exponent and fraction. In the
widening proof the first appended zero may supply an absent terminator.

This covers a subset of the standard. It provides no rounding or narrowing,
general encoder from numbers, arithmetic, quire, elementary functions, text
I/O or IEEE conversions. Full compliance under §1.4 is outside this scope.

From the repository root, with the pinned Lean and Lake dependencies, run

```sh
lake build --wfail +Silmaril.Numeric.Unum.TypeIII.Thms +Silmaril.Numeric.Unum.TypeIII.Examples
```

These targets include the proof modules. The examples exercise widths 2, 8,
16 and 32, rejection of invalid inputs, both signs, truncated fields, the
exceptional encodings, widening and the shared exact and enclosure views.
