# Scientific literals and certified enclosures

Open `Silmaril.Numeric.Approx`. The [input](../../../../Silmaril/Numeric/Approx/Literal/Defs.lean)
`Literal.mk neg m negExp e` represents the rational
$(-1)^{\mathrm{neg}}m\,10^{E}$ with $E=-e$ when `negExp` is true and $E=e$ otherwise.
For example, `⟨true, 125, true, 3⟩` represents $-0.125$.
The operand sign is available even when the mantissa is zero.

## Syntax and exact values

Lean passes only `m negExp e` to `OfScientific`. Unary minus operates on the result.
`l.notationValue` follows that order using the carrier's existing instances.
For signed directed rounding, pass the sign to the rounder. Negating an
upward-rounded positive input can put the result below the negative input.

[The exact laws](../../../../Silmaril/Numeric/Approx/Literal/Thms.lean) relate
notation on rationals and reals to `l.value`. Every input has an exact decimal
`l.exact`. The partial dyadic conversion succeeds precisely when the returned
dyadic represents the input.

## Points, cells and balls

`l.Contains x` means the finite observation of the exact input belongs to
`enclose x`. For a scalar, this requires equality with its observation.
For a cell, it allows the input to lie in an open interval or ray. It does
not supply a singleton proof. See the [core observations](approximation-core.md).

Given a center with a coherent rational view, `l.ball? center` reads the
already rounded center once and stores the absolute error as a rational radius.
It fails precisely for nonfinite centers. It keeps the original center bits.
The [radius laws](../../../../Silmaril/Numeric/Approx/Literal/Ball/Thms.lean)
prove containment, minimality at that center, and zero radius exactly for an
exact center. For example, enclosing $-1/10$ around $-1/8$ requires $1/40$.

To use a different radius carrier, apply `contains_ball_iff` with its finite
observation and certify that this radius covers the error. An inward-rounded
radius can fail that test. The construction installs no default policy for
mixed carriers. See [ball arithmetic](approximation-balls.md).

## Scalar rounding

Import [`Literal.Scalar.Thms`](../../../../Silmaril/Numeric/Approx/Literal/Scalar/Thms.lean).
The [operations](../../../../Silmaril/Numeric/Approx/Literal/Scalar/Defs.lean)
take a rounding mode explicitly. No binary64 intermediate is used.

| Operation | Result and overflow behavior | Error guarantee |
| --- | --- | --- |
| `l.binary F mode` | Packed binary16, binary32, binary64, binary128, bfloat16 or E5M2 with IEEE flags | At most one input quantum in every mode. The two signed directed results bracket the input. |
| `l.extended mode` | Canonical full-precision x87 register with flags. Use `Formats.Supported80.ofRaw?` on its value for the core view. | Same nearest-even [precision bound](rounding-precision.md) as packed binary, instantiated at x87 precision. |
| `l.decimal F mode` | Decimal32, decimal64 or decimal128 with flags and preferred quantum | Both nearest modes give at most half an input quantum. Directed errors are strictly below one quantum and satisfy `Decimal.ErrorBound`. |
| `l.fixed? F mode` | Q word or `none` precisely when the rounded coefficient is out of range | On success, at most half a step for either nearest mode and at most one step otherwise. |

For the floating formats the error guard is `l.magnitude ≤ maxFinite`.
Subnormals and rounding to signed zero are included. For binary and x87,
`radixTwo_half_quantum` gives the local half-quantum bound for nearest-even.
Their `Precision.errorBound` also gives a relative bound for normal inputs.
The guard is sufficient for finite delivery. Outside it, the single-rounding
specifications still determine the datum and flags. Overflow depends on the
rounded magnitude and can deliver infinity or a finite endpoint. A ball with
a finite saturated center can succeed even if the conversion flagged overflow.
Inspect the flags separately.

For each floating format, representability of the input implies exact delivery
with its supplied sign and empty flags in every mode. For Q, representability
is equivalent to successful exact delivery. See [finite grids](approximation-formats.md).

`binary_notation` and `decimal_notation` equate Lean's signed notation with
direct nearest-even conversion, including signed zero and the decimal cohort.
Q notation returns an optional word for an unsigned mantissa. Use `fixed?` for
a signed operand. For example, Q1.15 accepts $-1$ even though $+1$ overflows.
The x87 operation uses tininess after rounding and full precision throughout.
It does not emulate a control word or exceptions from x87 instructions.

## Opt in to legacy word and supported register syntax

Import the [optional instances](../../../../Silmaril/Numeric/Approx/Literal/Legacy/Defs.lean)
and open their scope. Neither the ordinary scalar imports nor the optional
import alone activates these instances.

```lean
import Silmaril.Numeric.Approx.Literal.Legacy.Defs
import Silmaril.Numeric.Approx.Complex.Defs

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754
open scoped Literal.Legacy

example : Rect F32 := 1.25
example : Rect F64 := -1.25
example : Formats.Supported80 := 9007199254740993.0
example : Result Formats.Supported80 :=
  (Literal.mk true 0 true 1).supported80 .nearestTiesToEven
```

`F32` and `F64` use the lossless equivalences from the packed binary
carriers. Their unary minus toggles the sign bit, even for zero.
Negating a `Rect` also negates its imaginary zero. For `Supported80`,
the unsigned token uses full x87 precision. Use `l.supported80 mode`
for a signed operand, including negative zero. This named operation keeps
the flags and always returns a canonical supported register. The scope
adds no negation instance and leaves the raw register and packed binary
instances unchanged.

The [agreement laws](../../../../Silmaril/Numeric/Approx/Literal/Legacy/Thms.lean)
include `f32_spec`, `f64_spec` and `supported80_spec`.
`radixTwo_zero` gives the supplied zero sign and empty flags.
`radixTwo_overflow` tests the rounded magnitude against the largest finite
value. With nearest-even syntax, signed infinity is equivalent to overflow.
Overflow also raises inexact. Directed x87 conversion may instead saturate
at the signed finite endpoint. Syntax returns only the value. Use
`l.binary` or `l.supported80` to inspect flags.

## Lift a rounding contract

`ball?_of_contract` uses a [format error contract](approximation-formats.md)
to prove success, containment and a bound on the tight rational radius.
`ball?_of_map` transports this result through a lossless change of carrier,
such as `Binary32.equivF32` or `Binary64.equivF64`. Use `rational_contract`
for operations specified directly on signed rationals. Passing a rational
forgets a zero sign and a preferred decimal quantum.

`l.binaryBall? F center` uses the [ball storage operation](approximation-balls.md)
to round the radius toward positive infinity. It succeeds exactly when the
tight rational ball exists and its radius fits the chosen binary range.
`binaryBall?_of_contract` lets callers establish success from an upper bound
on that radius. The center conversion and radius format are independent.

```lean
import Silmaril.Numeric.Approx.Literal.Scalar.Thms

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example (l : Literal) (h : l.magnitude ≤ Std.Interchange.binary16.fmt.maxFinite) :
    ∃ b, l.ball? (l.notationValue : Binary16) = some b ∧ l.Contains b ∧
      b.radius ≤ Precision.errorBound Std.Interchange.binary16.fmt l.magnitude := by
  rw [l.binary_notation .binary16]
  exact l.ball?_of_contract (Literal.binary_error .binary16) h
```

## Posits, pairs and unum cells

[Posit balls](../../../../Silmaril/Numeric/Approx/Literal/Posit/Thms.lean)
use the [2022 posit rounding rule](unum-type-iii.md).
`posit_notation` agrees with one `Posit.roundRat` on the signed input.
`posit_error` and `posit_ball` use `Posit.errorBound`, including nonzero
underflow and overflow saturation. There is no input range guard. Zero radius
is equivalent to representability. In four bits, $-2.25$ rounds to $-4$.
The tight radius is $1.75$, greater than half the distance from $-4$ to $-1$.

[Finite double-double balls](../../../../Silmaril/Numeric/Approx/Literal/DoubleDouble/Thms.lean)
use the checked pair conversion on `l.value`. This operation rounds a high
word, rounds the residual and normalizes. It does not implement a single
rounding to a wider IEEE grid. For input magnitudes up to the binary64
maximum, `doubleDouble_ball` bounds the radius by
$\max(2^{-106}|x|,2^{-1075})$. If a finite pair represents the input and
conversion succeeds, `doubleDouble_exact` gives a normalized exact result
with empty flags. Rejection remains observable.

[Type I unums](unum-type-i.md) supply `Word.notation_contains` and
`Word.notation_singleton_iff`. The exact input belongs to the word's
enclosure. The result denotes a singleton exactly on the environment's
grid. A gap or an overflow ray remains a set of real observations.

For [Type II unums](unum-type-ii.md), `E.encode_spec l.value w` says
`l.Contains (E.decode w) ↔ E.encode l.value = w`. The word denotes a singleton
exactly at a knot. The environment remains explicit.

## Check the proofs

```sh
lake build --wfail +Silmaril.Numeric.Approx.Literal.Thms \
  +Silmaril.Proofs.Numeric.Approx.Literal.Ball.Radius \
  +Silmaril.Numeric.Approx.Literal.Ball.Thms +Silmaril.Numeric.Approx.Literal.Tests \
  +Silmaril.Proofs.Numeric.Approx.Literal.Scalar.Conversion \
  +Silmaril.Numeric.Approx.Literal.Scalar.Thms +Silmaril.Numeric.Approx.Literal.Scalar.Tests \
  +Silmaril.Numeric.Approx.Literal.Posit.Thms +Silmaril.Numeric.Approx.Literal.Posit.Tests \
  +Silmaril.Numeric.Approx.Literal.DoubleDouble.Thms +Silmaril.Numeric.Approx.Literal.DoubleDouble.Tests \
  +Silmaril.Proofs.Numeric.Approx.Literal.Legacy.Overflow \
  +Silmaril.Numeric.Approx.Literal.Legacy.Thms +Silmaril.Numeric.Approx.Literal.Legacy.Tests
```
