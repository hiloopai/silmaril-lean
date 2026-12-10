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
