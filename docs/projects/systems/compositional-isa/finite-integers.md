# Exact and safe integers in binary formats

The [definitions][defs] use the existing [`Std.BinFormat`][format] and
[`Grid.Rep`][grid]. Write `p = f.prec`, including the implicit leading bit
in interchange formats, and `n = |z|` for an integer `z`.

## Finite exactness

`IntegerExact z` requires a representable magnitude and `n ≤ f.maxFinite`.
The grid alone allows arbitrarily large exponents. The [theorems][thms]
give two equivalent tests for the grid part.

- `integerExact_iff` allows any `n = k × 2^s` with natural `k < 2^p` and
  natural `s`. A negative exponent in a grid witness implies `n < 2^p`,
  so exponent zero suffices. The format already guarantees `p ≥ 2` and
  `emax ≥ 1`, hence `emin = 1 − emax ≤ 0` and `qmin ≤ 0`.
- `integerExact_iff_dvd` specializes to `2^(p−1+s) ≤ n < 2^(p+s)`.
  In this binade, `n` must be divisible by `2^s`.

For every [interchange format][binary] and rounding direction,
`integerExact_iff_inexact_false` equates finite exactness with the absence
of the inexact flag in `Binary.ofRatWith`. For an exact integer the packed
value decodes to its sign and magnitude with all flags clear. Zero converts
to positive zero. Conversion is injective on the entire set of exact integers.

The optional [packed integer header][packed] uses
[`Precision.datum_finite`][precision] for the converse. In every interchange
format, `Binary.integerExact_iff_exists` equates exactness with the existence
of a word decoding to the integer's sign and magnitude (positive sign for
zero). `Binary.integerExact_iff_datum` uses the actual result of conversion
in any chosen rounding direction. Neither law assumes `p ≤ emax`.

## Contiguous ranges

Assume **`p ≤ emax`** so the binade starting at `2^p` is in range.
`exact_radius_iff` proves the largest centered interval of finite exact
integers has radius `2^p`. `IntegerSafe` requires the integer and both
unit neighbors to be exact. `integerSafe_iff` proves this means `n < 2^p`.

For round-to-nearest, ties-to-even, `unique_radius_iff` proves that
`2^p − 1` is also the largest centered radius within which **no other
integer anywhere** converts to the same packed value. The comparison omits
flags. This is a statement about a contiguous interval. It does not assert
that every individual integer outside it has a rounding collision.

| Magnitude | Binary64 (`p = 53`) | Result for either sign, nearest ties to even |
| --- | ---: | --- |
| `2^p − 1` | 9007199254740991 | Safe and exact |
| `2^p` | 9007199254740992 | Exact endpoint, outside the safe interval |
| `2^p + 1` | 9007199254740993 | Inexact, same bits as the signed endpoint |
| `2^p + 2` | 9007199254740994 | Exact again, outside the safe interval |

The safe interval agrees with the limit in [I-JSON §2.2][ijson] and the
repository's [JSON profiles][json]. Unit-neighbor safety is a local
definition. The conversion proof uses the [standard core][core] model of
[IEEE 754-2019][ieee] §§3.3–3.4, 4.3 and 7.6. It covers the executable
rational-to-binary conversion on integer inputs. It makes no general IEEE
conformance claim and does not verify hardware casts or JSON parsers.

## Verification

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.Integers.Examples +Silmaril.Numeric.Ieee754.Integers.Binary.Examples
```

The [examples][examples] check the exponent condition for six interchange
formats, a short exponent range, signed binary64 boundaries, spacing four
and `2^100`. Separate kernel evaluations check bits and flags for both
signs of the first midpoint, upward rounding, exact neighbors, the binary16
finite maximum and overflow.
The [packed examples][packed-tests] exclude every binary64 encoding of
`2^53 + 1`, establish existence for `−(2^53 + 2)` and rule out exact
binary16 conversion of 65536 on overflow toward zero.

[defs]: ../../../../Silmaril/Numeric/Ieee754/Integers/Defs.lean
[thms]: ../../../../Silmaril/Numeric/Ieee754/Integers/Thms.lean
[examples]: ../../../../Silmaril/Numeric/Ieee754/Integers/Examples.lean
[packed]: ../../../../Silmaril/Numeric/Ieee754/Integers/Binary/Thms.lean
[packed-tests]: ../../../../Silmaril/Numeric/Ieee754/Integers/Binary/Examples.lean
[precision]: ../../../../Silmaril/Numeric/Ieee754/Precision/Binary/Thms.lean
[format]: ../../../../Silmaril/Numeric/Ieee754/Std/Format.lean
[grid]: ../../../../Silmaril/Numeric/Ieee754/Std/Round.lean
[binary]: floating-point.md
[core]: ../../../Ieee754Std.md
[ijson]: https://www.rfc-editor.org/rfc/rfc7493.html#section-2.2
[json]: ../../../../Silmaril/Formats/JsonNumbers/Thms.lean
[ieee]: https://standards.ieee.org/ieee/754/6210/
