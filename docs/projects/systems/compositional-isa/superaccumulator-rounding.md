# Integer final rounding of an exact binary reduction

Use [`Superaccumulator.Rounding.finish`](../../../../Silmaril/Numeric/Superaccumulator/Rounding/Defs.lean)
on a [dense state](superaccumulator.md) after the last merge. For a list
of packed inputs, `Rounding.sumWith mode xs` and `Rounding.dotWith mode pairs`
use the existing dense folds. For a [sparse state](superaccumulator-binned.md),
pass `a.toDense` to `Rounding.finish`. The original APIs remain available.

The [public theorem](../../../../Silmaril/Numeric/Superaccumulator/Rounding/Thms.lean)
`finish_eq` gives equality with `State.finish` for every interchange
format, operation, rounding direction, signed total and summary. Equality
includes every packed bit and all five flags. There is no hypothesis on the
input count, capacity or construction of the state. `sumWith_eq` and
`dotWith_eq` identify the result with one delivery of the decoded exact
reference, including nonfinite inputs.

## Numeric path

For a total $z$, let $n=|z|$ and $e=q_{\min}$ for a sum or $2q_{\min}$
for a dot. The exact magnitude is $n\,2^e$. The sign of a nonzero total
survives even if rounding produces zero. An exact zero uses the summary's
`zeroSign` rule and takes a separate packing path.

For $n>0$ and precision $p$, the precision-only quantum exponent is
$q_u=\lfloor\log_2 n\rfloor+e-(p-1)$. Gradual rounding uses
$q=\max(q_u,q_{\min})$. At either exponent, `roundAt` forms

$$
A=n\,2^{\max(e-q,0)},\qquad D=2^{\max(q-e,0)},\qquad
m=\lfloor A/D\rfloor,\qquad r=A\bmod D.
$$

A zero remainder is exact. Otherwise `accuracyOfFraction` compares $2r$
with $D$. The shared [significand rounder](../../../../Silmaril/Numeric/Ieee754/Rounding.lean)
uses parity for nearest-even, the larger magnitude for ties-away, and
the sign for directed rounding. Recomputing the packing exponent handles
a carry into the next binade. `normalization_exact` proves the resulting
division has zero remainder.

| Decision | Integer test |
| --- | --- |
| Overflow | The gradually rounded magnitude exceeds the largest finite value. The sign and direction select infinity or saturation. |
| Inexact | Overflow or a nonzero remainder in gradual rounding. |
| Underflow | A nonzero remainder in gradual rounding and a precision-only rounded magnitude below the least normal. |

Comparisons check zero and the leading exponent first. Only equal binades
need aligned coefficients. For tininess after rounding, reuse the rounded
coefficient if the two quantum exponents agree. Otherwise round the
**original** magnitude at $q_u$ for the flag test only. The packed result
always comes from rounding at $q$.

### Same bits, different flags

In binary16 let $N=2^{-14}$ be the least normal and $u=2^{-24}$ the least
subnormal. With nearest-even, both $N-u/2$ and $N-u/4$ deliver $N$ with
inexact set. The first is exactly representable at unbounded exponent and
is tiny. The second rounds to $N$ at unbounded exponent. Only the first
raises underflow. At the other end, truncation of 65520 and 65536 gives
65504 with inexact set in both cases. Only 65536 raises overflow.

## Scope and verification

Numeric execution uses arbitrary-precision natural and signed integers.
`Magnitude.value` is solely a rational specification. When an exceptional
presence bit is set, `finish` calls the shared summary and delivery
functions with a dummy zero. The proof shows that this outcome is independent
of the numeric total. NaN canonicalization and sticky invalid follow the
existing reduction policy. Input classification and accumulation are
unchanged. No fixed-width, constant-time or speed guarantee is made.

The proof uses the [quotient residual theorem](../../../../Silmaril/Numeric/Ieee754/Residual.lean)
and [IEEE grid bridge](../../../../Silmaril/Numeric/Ieee754/Std/CoreBridge.lean).
`roundAt_eq` and `lost_eq` establish magnitude and exactness.
`tinyAfter_eq`, `finiteFields_eq` and `numeric_eq` connect the two grids,
packing and flags to IEEE delivery. The underlying rules are described in
[IEEE 754-2019, §§3.4, 4.3, 6.3 and 7.4–7.6](https://doi.org/10.1109/IEEESTD.2019.8766229).

The [kernel examples](../../../../Silmaril/Numeric/Superaccumulator/Rounding/Tests.lean)
check merged sums and dots, both threshold pairs above, tie parity,
signed zeros, exceptional inputs, cancellation of oversized binary64
products and an exact binary128 dot. From the project root run

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Rounding.Tests
```
