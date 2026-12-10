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

## Check the proofs

```sh
lake build --wfail +Silmaril.Numeric.Approx.Literal.Thms \
  +Silmaril.Proofs.Numeric.Approx.Literal.Ball.Radius \
  +Silmaril.Numeric.Approx.Literal.Ball.Thms +Silmaril.Numeric.Approx.Literal.Tests
```
