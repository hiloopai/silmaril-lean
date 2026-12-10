# Type I unums

## Sources and scope

The format is John L. Gustafson's original variable-length binary unum from
[*The End of Error: Unum Computing*](https://www.routledge.com/The-End-of-Error-Unum-Computing/Gustafson/p/book/9781482239867),
first edition, CRC Press, 2015, ISBN 9781482239867. See
[“The complete unum format”, pp. 55–74](https://doi.org/10.1201/9781315161532-10),
especially “Unum format: Flexible range and precision”, “Special values in a flexible
precision environment”, “Converting exact unums to real numbers” and “Inexact unums”.
For the single-word interval interpretation see
[“Hidden scratchpads and the three layers”, pp. 75–104](https://doi.org/10.1201/9781315161532-11),
“Moving between layers”, in particular `unum2g`.

* Gustafson, [*A Radical Approach to Computation with Real Numbers* (2016)](http://www.johngustafson.net/pubs/RadicalApproach.pdf),
  §1, PDF pp. 1–2, Fig. 1, gives the name Type I and a 29-bit example.
  PDF SHA-256 `ff5f027a390fbae9247273136fb2d7a78e32568a3f5ac13cc8bdc8f994da29af`.
  The later sections describe a different format.
* Cross-check against G. Scott Lloyd's LLNL port at
  [`59ab2b9f`, environment constants](https://github.com/llnl/unum/blob/59ab2b9f83bed20e05180d417fa957e480c21205/src/uenv.c#L142-L174),
  [`bigu`](https://github.com/llnl/unum/blob/59ab2b9f83bed20e05180d417fa957e480c21205/src/support.c#L49-L62)
  and [`unum2g`](https://github.com/llnl/unum/blob/59ab2b9f83bed20e05180d417fa957e480c21205/src/conv.c#L596-L661).
  These distinguish the last finite pattern at short widths from the reserved
  pattern at both maximum widths.

## One word

[`Word E`](../../../../Silmaril/Numeric/Unum/TypeI/Defs.lean) belongs to
`Silmaril.Numeric.Unum.TypeI`. The environment `E = {es, fs}` counts bits
in the two size tags. Reading from most to least significant bit gives

| Field | Sign | Biased exponent e | Fraction f | ubit | w − 1 | t − 1 |
|---|---:|---:|---:|---:|---:|---:|
| Bits | 1 | w | t | 1 | es | fs |

Widths range from 1 to 2^es and 2^fs respectively. A zero-length tag selects
width one. `pack` returns an unsigned integer, with leading zeros implicit.
`unpack?` rejects nonzero high bits beyond the sign position. The environment
is external. There is no byte order, framing or requirement to use the shortest
encoding. The mathematical model imposes no machine limits on tag lengths.

The bias is 2^(w−1) − 1. The unsigned coordinate `near` is the exact dyadic
`(if e = 0 then f else 2^t + f) × 2^(max(e,1) − bias − t)`.
`far` increments f before applying the same formula. These are lattice
coordinates. Inspect `kind` before using either as an endpoint.

| Magnitude fields | ubit clear | ubit set |
|---|---|---|
| All ones at both maximum widths | Signed infinity | Sign 0 quiet NaN, sign 1 signaling NaN |
| Last finite pattern at these widths | Signed point | Open ray from the point toward signed infinity |
| Any other pattern | Signed point | Open gap between signed near and signed far |

At any shorter width the last finite pattern has all ones. At both maximum
widths it lies one step below all ones. Negative gaps run from −far to −near.
Exact zeros of either sign denote the same number. A set ubit at zero selects
a side of zero. The two NaNs have no numeric value or payload.

## Verification

The [theorem header](../../../../Silmaril/Numeric/Unum/TypeI/Thms.lean)
establishes the width bound and both codec directions. `far_eq` and
`near_lt_far` give the positive step. `carry` handles exponent changes,
including the first normal. `gap_successor` constructs a valid point at the
same widths whose magnitude field is exactly one greater and whose coordinate
is `far`. Adjacency is local to the widths. Wider words can lie inside a gap.

The [examples](../../../../Silmaril/Numeric/Unum/TypeI/Tests.lean) check
the tiny environment, short widths, malformed input, carries, and both strict
inequalities for 6.022 × 10^23 in Fig. 1.

```sh
lake build --wfail +Silmaril.Numeric.Unum.TypeI.Tests \
  +Silmaril.Proofs.Numeric.Unum.TypeI.Codec +Silmaril.Proofs.Numeric.Unum.TypeI.Lattice
```

This development covers individual words. It supplies no ubound pairs,
arithmetic, rounding, normalization to shortest form, traps or status flags.

## Sets and exact extraction

[`Enclosure.Defs`](../../../../Silmaril/Numeric/Unum/TypeI/Enclosure/Defs.lean)
installs the [shared `Approx.Enclosure`](../../../../Silmaril/Numeric/Approx/Core/Defs.lean)
on `Word E`. The five `enclose_…` laws in
[`Enclosure.Thms`](../../../../Silmaril/Numeric/Unum/TypeI/Enclosure/Thms.lean)
describe each case. Gaps and rays use the image of a strict real interval
under `Value.finite`. This excludes both endpoints, including an infinite
endpoint of a ray. The interval contains all intervening reals.

`enclose_infinite` proves gaps and rays have infinitely many observations.
`isPoint_iff` characterizes the singleton cases precisely. The singleton
for NaN contains the unordered observation `WithNaN.nan`. No numeric
comparison with NaN succeeds. There is no point-valued view of arbitrary
words. Use `Approx.point` only with a proof of `Approx.IsPoint`.

## Binary interchange embedding

[`Word.ofBinary`](../../../../Silmaril/Numeric/Unum/TypeI/Binary/Defs.lean)
accepts a concrete [`Ieee754.Binary F`](../../../../Silmaril/Numeric/Ieee754/Defs.lean)
and a proof of `E.fits F`. The source is the repository's
[`Std.Interchange.decode`](../../../../Silmaril/Numeric/Ieee754/Std/Encoding.lean)
for implicit leading bits. See [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229)
§3.4 for binary interchange encodings and §6.2.1 for the NaN convention.
The translation is a library choice. It requires `w ≤ 2^es` and `t ≤ 2^fs`.

| Source | w | t | es | fs |
|---|---:|---:|---:|---:|
| IEEE binary16 | 5 | 10 | 3 | 4 |
| IEEE binary32 | 8 | 23 | 3 | 5 |
| IEEE binary64 | 11 | 52 | 4 | 6 |
| IEEE binary128 | 15 | 112 | 4 | 7 |
| bfloat16 | 8 | 7 | 3 | 3 |
| E5M2 with infinities | 5 | 2 | 3 | 1 |

`Env.forFormat_fits F` supplies the proof for the automatic choice
`Env.forFormat F`. `Env.fits_iff` proves componentwise minimality for
copying the fields. It makes no minimality claim for other translations.
The last two rows use the same decoder without being IEEE interchange standards.

The [embedding theorems](../../../../Silmaril/Numeric/Unum/TypeI/Binary/Thms.lean)
quantify over all source bits and every adequate environment.

* `fields_ofBinary` preserves widths, sign, exponent and fraction for
  finite inputs, with the ubit clear. This preserves the zero, subnormal
  and normal field classes. Both signed zero words denote real zero.
* `ofBinary_spec` proves equality of finite magnitudes and signs and
  preservation of infinity sign and NaN signaling class. IEEE special
  values use the full-width reserved Type I patterns. A nonzero NaN
  fraction with its top bit clear is signaling. The source NaN sign and
  payload are discarded. `ofBinary_reflects_datum_eq` shows that equal
  words imply equal IEEE data. Distinct NaN bit strings can give equal words.
* `enclose_ofBinary`, `isPoint_ofBinary` and `point_ofBinary` identify
  the singleton observation and its proof-based extraction. The observation
  forgets zero sign and NaN class. Comparing word bits, comparing IEEE data
  and ordered numeric equality are different operations.
* `enclose_adjacent` starts from two same-sign finite IEEE data whose
  magnitude fields differ by one step, with or without a fraction carry.
  Setting the nearer word's ubit then gives exactly the open interval
  between the signed values. This excludes an IEEE overflow transition.
  An all-ones IEEE exponent can still denote a finite Type I magnitude.

This is a value and class embedding. The packed layouts differ. No IEEE
operation, flag, signaling side effect or rounding behavior is transferred.
Decimal, explicit leading bits (x87), NaN boxing, finite-only encodings and
conversion of general intervals back to IEEE are outside this translation.

[Enclosure examples](../../../../Silmaril/Numeric/Unum/TypeI/Enclosure/Tests.lean)
check signed zeros, the open negative gap at zero, and a non-singleton ray.
[Binary examples](../../../../Silmaril/Numeric/Unum/TypeI/Binary/Tests.lean)
check the six capacities, binary128 data, binary16 edge encodings, a NaN
collision, and a signed gap spanning the subnormal-to-normal transition.

```sh
lake build --wfail +Silmaril.Numeric.Unum.TypeI.Enclosure.Tests \
  +Silmaril.Numeric.Unum.TypeI.Binary.Tests \
  +Silmaril.Proofs.Numeric.Unum.TypeI.Enclosure.Values \
  +Silmaril.Proofs.Numeric.Unum.TypeI.Binary.Embedding
```
