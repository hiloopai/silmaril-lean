# Type II unums

A Type II word names a cell of the projective real line. The lattice is part of
the interpretation. For example, the four-bit word `0101` means the open
interval `(1, 2)` with lattice `{1, 2}` and `(1, 10)` with lattice `{1, 10}`.
The word `1000` means the same single, unsigned infinity in both.

Import the [theorem header](../../../../Silmaril/Numeric/Unum/TypeII/Thms.lean)
for the laws in `Silmaril.Numeric.Unum.TypeII`. The
[definitions](../../../../Silmaril/Numeric/Unum/TypeII/Defs.lean)
give the decoder and the connection to the
[shared approximation core](../../../../Silmaril/Numeric/Approx/Core/Defs.lean).

## Source and scope

John L. Gustafson, [*A Radical Approach to Computation with Real Numbers*](http://www.johngustafson.net/pubs/RadicalApproach.pdf),
author's PDF dated 2017-06-20, SHA-256
`ff5f027a390fbae9247273136fb2d7a78e32568a3f5ac13cc8bdc8f994da29af`.

- §3.1, PDF p. 3, Fig. 2 gives the projective interpretation and two-bit circle.
- §3.4, PDF p. 6, Fig. 5 introduces ±1 and identifies the low bit as the uncertainty bit.
- §§4.1–4.2, PDF pp. 8–9, Fig. 8 specify the u-lattice, reflection by sign and
  reciprocal, and the four-bit example.

Gustafson's [*Unums 2.0* slides](http://www.johngustafson.net/presentations/Unums2.0.pdf),
PDF dated 2016-06-05, slides 5, 12, 15–20, SHA-256
`cf4f68a7c684db76ca5f5477b319c170d340f4b594b9caa58d5a614e06cc56f9`,
also show the original bit patterns. This development models individual words
of that proposal. It makes no claim of conformance to a later posit standard.

## Reading a word

For width `m = n + 2`, let `q = quarter n = 2^n`. `Word n` is an unsigned
index less than `4q = 2^m`. `ofBits` and `toBits` are inverse conversions
to and from `BitVec (n + 2)`. There are no reserved encodings.

`Env K n` supplies a strictly increasing table `u` of length `⌊q/2⌋`.
For two bits the table is empty. At larger widths it has `2^(m−3)` entries
and starts at one. The laws hold over a linearly ordered field.
Use `K = ℝ` for arbitrary real entries, including irrational ones.
Use `K = ℚ` to compute the endpoints by exact rational arithmetic.

1. `magnitude` enumerates zero, the reciprocals of the entries greater than
   one in reverse order, then the table. `knot` prepends the negatives of
   the nonzero magnitudes in reverse order.
2. `cut` rotates the circular word order by `2q` codes, so infinity has rank
   zero. Knot `i`, counting from zero, has rank `2i + 2`. Odd ranks are the
   open gaps. Ranks `1` and `4q − 1` are the lower and upper open rays.
3. `E.decode w = E.atRank (cut w)`. In the original word order, zero has
   code `0`, entry `u[i]` has code `q + 2i`, and infinity has code `2q`.
   The low bit is unchanged by the cut. It is clear for every exact value,
   including infinity, and set for every open cell.

## Membership and comparison

`Cell.contains` takes an `Option K`. Here `some x` means a finite value
and `none` means projective infinity. Neither ray contains infinity.

| Checked law | Meaning |
| --- | --- |
| `cut_cut`, `cut_next`, `cut_parity` | The rotation is its own inverse, commutes with circular successor and preserves the low bit. |
| `Env.magnitude_inv`, `Env.knot_neg`, `Env.knot_strictMono` | Reflected indices give reciprocal magnitudes and opposite knots. The finite knots are strictly increasing. |
| `Env.decode_zero`, `Env.decode_u`, `Env.decode_infinity_iff`, `Env.point_iff` | Characterize the distinguished codes and exactly which codes name finite points. |
| `Env.ordered` | Increasing ranks of distinct cells imply strict order for any finite members. |
| `Env.inhabited_cell`, `Env.partition`, `Env.decode_injective` | Every code has a member, every projective value belongs to exactly one code, and different codes decode differently. |

The cut locates infinity on the circle. It assigns no numerical order to
infinity. Two finite values in the same open cell can differ.

## Shared enclosures

`Approx.enclose (E.decode w)` is a set of possible observations. The map
`project` identifies both ends of `EReal` with the single projective infinity.
An observation belongs exactly when its projection belongs to the cell.
NaN is excluded. Thus `Cell.enclose_infinity` gives the **two** observations
`{Value.negInf, Value.posInf}` of **one** native point. No sign is chosen.
`Env.enclose_partition` gives a unique code for each extended real.

For rational lattices, `Cell.real` casts the endpoints before interpreting
an interval over all reals. `Env.decode_real` and `Env.enclose_real` show
that this agrees with decoding in the lifted real environment.
`Cell.real_contains` preserves and reflects membership for rational inputs.
`Env.isPoint_iff` and `Env.isPoint_rat_iff` allow `Approx.point` precisely
for even codes other than `2q`. There is no point view of arbitrary cells.

## Encoding rational and scientific inputs

For a rational lattice, supply the environment explicitly. These expressions
use Lean's existing rational literal syntax and return the unsigned word.

```lean
import Silmaril.Numeric.Unum.TypeII.Thms

open Silmaril.Numeric.Unum.TypeII Silmaril.Numeric.Approx

example {n : Nat} (E : Env ℚ n) : Word n := E.encode (-1.25e-1)
example {n : Nat} (E : Env ℚ n) : Word n := E.ofScaled (-125) (-3)

example {n : Nat} (E : Env ℚ n) (x : ℚ) :
    toValue x ∈ enclose (E.decode (E.encode x)) := E.encode_mem x
```

Both literal examples encode exactly `−125 × 10⁻³`. `Env.ofScaled` accepts
two signed integers and uses [`Exact.Decimal.ofScaled`](exact-values.md).
In Lean's [rational scientific notation](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Init/Data/Rat/Lemmas.lean),
`OfScientific.ofScientific m s e` takes a natural coefficient and exponent
magnitude. Only the exponent receives the sign bit `s` (`true` means
negative). Unary minus negates the coefficient before encoding.
`Env.encode_scientific` and `Env.encode_neg_scientific` relate these two
forms to `ofScaled`. Zero has a single encoding. No new literal or point
instance is installed on the raw word.

The encoder bisects the ranks strictly between `0` and `4q`. At each
step it compares the input with the knot at the midpoint. Equality returns
that exact rank. A strict comparison selects the corresponding open half.
When only one rank remains, it is the intervening odd code, possibly a ray.
The final rotation restores the original word order. The recursion starts at
depth `n + 1`, so at most `n + 1` knot lookups are needed. The cost of
an individual lookup and of exact rational arithmetic depends on the
environment and the operands.

The [search proof](../../../../Silmaril/Proofs/Numeric/Unum/TypeII/Encoding.lean)
uses the partition and strict order to keep the unique containing rank inside
the open search range. It gives the following public guarantees.

| Checked law | Meaning |
| --- | --- |
| `Env.encode_spec`, `Env.ofScaled_spec` | A word's shared enclosure contains the exact input if and only if the encoder returns that word. |
| `Env.encode_point_iff`, `Env.isPoint_encode_iff`, `Env.encode_singleton_iff` | The output is a point with exactly the input value if and only if the input equals a knot. |
| `Env.encode_between_iff`, `Env.encode_below_iff`, `Env.encode_above_iff` | Strict inequalities characterize each adjacent gap and both outer rays. |
| `Env.encode_zero`, `Env.encode_ne_infinity`, `Env.encode_only_finite` | Zero returns code zero. Rational inputs never return the infinity code or admit a nonfinite observation. |

For example, `0.1` maps to `0001` with lattice `{1, 2}`, meaning
`(0, 1/2)`. With `{1, 10}` it maps to `0010`, meaning exactly `1/10`.
There is no rounding to a nearby knot or saturation at an extreme.

## Limits and verification

The reflection laws concern lattice indices. Word-level arithmetic, rounding,
sets of real numbers (SORNs) encoded as bit masks, operation tables and ISA
semantics are outside this development. Real-valued interpretation is
mathematical. Encoding and decoding are executable for rational lattices.

The [tests](../../../../Silmaril/Numeric/Unum/TypeII/Tests.lean) check complete
two-, three- and four-bit tables, the alternative decimal lattice, wraparound,
open real membership, singleton eligibility and the infinity enclosure.
Literal checks exercise both signs, both exponent directions, zero, exact
endpoints, gaps and rays. Executable checks use a 32-bit environment with
`2^29` entries computed on demand. Axiom guards cover the partition, cast,
singleton, search and signed literal laws.

```bash
lake build --wfail +Silmaril.Numeric.Unum.TypeII.Defs \
  +Silmaril.Proofs.Numeric.Unum.TypeII.Mapping \
  +Silmaril.Proofs.Numeric.Unum.TypeII.Observations \
  +Silmaril.Proofs.Numeric.Unum.TypeII.Encoding \
  +Silmaril.Numeric.Unum.TypeII.Thms +Silmaril.Numeric.Unum.TypeII.Tests
```
