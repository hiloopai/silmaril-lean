# Equation of time

`Silmaril.Science.Astronomy.EquationOfTime.{Defs,Thms}` models the equation of
time as apparent minus mean solar hour angle at the same instant and meridian.
Hour angles are positive westward. A positive result means a sundial ahead of
mean solar time. The abstract interface `SolarPhases Instant` takes both hour
angles from the caller and represents their difference in `Real.Angle`.

`wrapRadians` chooses the representative in `(-π, π]`, so both half-turn
lifts map to `π`. `radiansToMinutes` applies the exact convention of 1440
minutes per turn, with inverse `minutesToRadians`. The resulting scalar equation
of time belongs to `(-720, 720]` minutes.

## Pinned series

NOAA Global Monitoring Division, *General Solar Position Calculations*, page 1,
defines the fractional-year argument `γ` and a five-term equation-of-time
estimate. The pinned PDF has SHA-256
`7fa1fdb5f6b5c05ab1ec3ffde92e6fb2d5df98bf1a87055075ae2c3c1240a627`.
The document's true solar time equation adds `eqtime`, giving the sign convention
above. [NOAA source PDF](https://gml.noaa.gov/grad/solcalc/solareqns.PDF)

```text
γ = (2π / daysInYear) * (dayOfYear − 1 + (hour − 12) / 24)
S(γ) = 0.000075 + 0.001868 cos γ − 0.032077 sin γ
       − 0.014615 cos(2γ) − 0.040849 sin(2γ)
```

Supply a one-based ordinal day and a leap-year flag for the same calendar year.
`CalendarArgument.Valid` checks the ordinal range and `0 ≤ hour < 24`. Use
`hour = hh + mm/60 + ss/3600` if the chosen clock supplies subhour fields. The
fixtures use Gregorian dates and UTC clock fields for this input. A caller
starting with an ephemeris or orientation epoch must first obtain calendar and
clock fields under its chosen time convention. The interface accepts these
fields directly and assigns no time scale to them. When both inputs use the
same year length, `fractionalYear_error` propagates ordinal-day and clock-hour
errors into a bound on `γ`. A comparison across different year lengths can
supply its own bound on the two real arguments.

`noaaRadians` evaluates `S`. `noaaPublishedMinutes` uses the printed factor
`229.18`, and `noaaMinutes` uses the exact factor `720/π`. The difference is
bounded by `|720/π − 229.18| * 0.089484` minutes.

## Conditional bounds

At the instant of interest, supply a real lift of the abstract phase and a
reference model for that lift. The model consists of the same five-term series
evaluated at a reference argument with reference coefficients, plus an additive
residual. Given a bound `δγ` on the argument difference, a bound `δc` on the sum
of absolute coefficient differences, and a bound `δr` on the absolute
reference residual, Lean proves the angular error budget
`B = 0.144873 * δγ + δc + δr`. Each first harmonic is 1-Lipschitz, each second
harmonic contributes a factor of 2, and the trigonometric basis has magnitude
at most 1 for the coefficient bound.

The guard `|S(γ)| + B < π` puts the whole permissible lift interval in the
interior of the scalar branch. The uniform estimate `|S(γ)| ≤ 0.089484` gives
the sufficient guard `0.089484 + B < π`. Under the guard, the scalar error is
bounded by `(720/π) * B` minutes with exact conversion. The bound for NOAA's
published minutes includes its multiplier rounding term. The caller supplies
the reference-model residual bound for the physical model and coverage of
interest. The fixtures below exercise the formula at sampled inputs.

## Reproduce the cases

The CSV records radians and both minutes outputs at ten inputs, including
January 1 at midnight and noon, leap day, matching quarter-phase inputs in
common and leap years, and positive and negative seasonal values. The values
were evaluated at 70 decimal digits and recorded to 18 significant digits.
The standard-library Python check recomputes them with binary64 arithmetic.
The Lean file checks exact values at `γ = 0` and `γ = π/2`, both year lengths,
and the cut convention. [Reference cases](../../../tests/science/equation-of-time/reference.csv)

```sh
source_pdf=$(mktemp)
curl --fail --location https://gml.noaa.gov/grad/solcalc/solareqns.PDF -o "$source_pdf"
printf '%s  %s\n' 7fa1fdb5f6b5c05ab1ec3ffde92e6fb2d5df98bf1a87055075ae2c3c1240a627 "$source_pdf" | sha256sum --check
rm "$source_pdf"
lake build --wfail +Silmaril.Science.Astronomy.EquationOfTime.Thms
lake env lean -DwarningAsError=true tests/science/equation-of-time/Reference.lean
python3 -I tests/science/equation-of-time/check_reference.py
```
