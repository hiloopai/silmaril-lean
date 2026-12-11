# Choosing a numeric approximation

Start with the claim you need. A **point** describes the stored value.
A **witness** pairs it with a target. An **enclosure** describes a set of
possible values. To certify accuracy, prove an error bound or show that
the target belongs to the enclosure.

## Import only the laws you need

Prefix the paths below with `Silmaril.Numeric.`. Use `.Defs` for the
definitions and `.Thms` for the laws and proof-backed instances. Paths
already ending in `Thms` are complete. `Approx.Core.Thms` suffices to compare
point observations and reason about singleton enclosures.

| I need to… | Start with | Add when needed |
| --- | --- | --- |
| Compare values or extract a point from a singleton | [`Approx.Core`](approximation-core.md) | [`Exact`](exact-values.md) for checked decimal and dyadic casts |
| Read binary, decimal, x87 or Q words and bound a conversion | [`Approx.Formats`](approximation-formats.md) | `Approx.Formats.ExactViews` for additional exact projections and double-double |
| Find finite neighbors or test integer round trips | [`Approx.Spacing`](approximation-spacing.md), [`Approx.Integer`](approximation-integers.md) | `Approx.Integer.Formats` or `Approx.Integer.Posit` for concrete grids |
| Track a target through arithmetic | [`Approx.Witness`](approximation-witness.md) | `Approx.Witness.IEEEThms` for binary and x87 operations, `Approx.Witness.NearestThms` for guarded nonfused error bounds |
| Round π, e, τ, π/2 or √2 | [`Approx.Constants`](approximation-constants.md) | `Approx.Witness` to carry the real target through later steps |
| Store a closed error ball | [`Approx.Ball`](approximation-balls.md) | `Approx.Ball.Binary` for outward storage |
| Interpret complex pairs | [`Approx.Complex`](approximation-complex.md) | `Approx.Complex.Bounds` for disks, `Approx.Complex.Profiles` for exceptional values and signed branch cuts |
| Convert a signed scientific literal | [`Approx.Literal`](approximation-literals.md) | `Approx.Literal.Ball` for the tight rational radius, `Approx.Literal.Scalar` for rounding and binary radii |
| Work with variable-width points, gaps or rays | [`Unum.TypeI`](unum-type-i.md) | `Unum.TypeI.Enclosure`, `.Binary` or `.Literal` |
| Encode in a chosen projective lattice | [`Unum.TypeII`](unum-type-ii.md) | Supply the lattice as an environment |
| Decode or round a 2022 posit | [`Unum.TypeIII`](unum-type-iii.md) | `Approx.Spacing` for directional gaps |

Use `Approx.Literal.Posit.Thms` or `Approx.Literal.DoubleDouble.Thms`
for literal balls around those carriers.

## Run the examples

For example, this exact change of carrier preserves the error against
any real target. Only the witness header is needed.

```lean
module
import Silmaril.Numeric.Approx.Witness.Thms

open Silmaril.Numeric Silmaril.Numeric.Approx

example (w : Witness Dyadic ℝ) :
    Witness.error (w.map Exact.Dyadic.toDecimal id) = Witness.error w := rfl
```

The [Lean examples](../../../../Silmaril/Numeric/Approx/Integration/Examples.lean)
bring the optional instances together in a test module. They export no API.
From the repository root, run

```sh
lake build --wfail +Silmaril.Numeric.Approx.Integration.Examples
```

- **Real target to certified ball.** The rational midpoint for π is paired
  with an erased real target. The constant theorem supplies a
  `Witness.Finite` bound of 10⁻³⁸. `CertifiedBall.ofMem` turns it into
  a closed ball containing π. For an arbitrary real, rational density
  proves existence within any positive tolerance. It supplies no executable
  choice or nearest rational.
- **One literal, several destinations.** −0.1 is an exact decimal and has
  no finite dyadic expansion. Around the nearest binary16 center, the tight
  radius is 1/40960. Outward binary16 storage uses 410 subnormal units.
  A Type I literal selects a gap in the example environment. Type II selects
  a containing cell on the supplied lattice. The 8-bit posit rounds to a
  point whose tight radius is 1/640. The posit exactness law then rules
  out every 8-bit encoding of −0.1.
- **IEEE to Type I.** With sufficient field widths, copying any IEEE word
  yields the singleton of its stored observation. Setting the ubit at
  binary16 one opens the interval (1, 1025/1024), excluding both endpoints.
  Copying an already rounded word cannot recover the original input.

## Read the guarantee

- `Representable` means membership in the image. A finite range can have
  gaps. A local ULP can differ from a directional gap. Neither by itself
  bounds an arbitrary operation. Use the conversion's admissibility proof,
  rounding mode and budget. The [binary precision law](rounding-precision.md)
  used here assumes in-range nearest-even conversion and gradual underflow.
- A witness alone asserts no bound. Scalar balls require finite fields and
  a nonnegative radius for membership. Outward storage can fail if the
  required radius exceeds the destination range. An enclosure yields a
  point only with a singleton proof.
- The shared point view forgets zero sign and NaN metadata. NaN is unordered.
  Check raw x87 words for support and inspect conversion flags separately.
  For directed rounding, pass the sign before rounding. Lean's unary minus
  acts after unsigned numeral conversion.
  Type II's projective infinity encloses both signed infinities. Posit NaR
  has the shared NaN observation but its native comparison is ordered.
  Posit rounding uses an appended-bit threshold, which need not be the
  arithmetic midpoint. There is no general half-gap guarantee.
