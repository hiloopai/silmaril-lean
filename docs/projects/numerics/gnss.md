# Civil GNSS receiver core

`Silmaril.Science.GNSS.Defs` models ideal code pseudorange for a finite batch at a
single reception epoch. `Silmaril.Science.GNSS.Thms` exposes the geometry and
error laws. It uses the shared Cartesian coordinates and Euclidean metric from
`Silmaril.Prelude.Geometry3`, backed by Mathlib.

## Input contract

- `Batch` gives the common reception instant and a `Fin n`-indexed family of
  observations, each with a satellite ID, emission instant and pseudorange in
  metres. The caller chooses the ID type. IDs may repeat and an empty batch
  imposes no constraints.
- `Instant` is a real SI-second count from a common origin on one continuous
  reference clock coordinate. `ClockBias` is a distinct type for the local
  reading minus the coordinate at the same instant, in seconds. A positive
  bias means the local clock reads ahead. The receiver bias is at reception
  and each satellite bias is at its emission instant.
- `Position` holds a shared `Vec3 ℝ` in metres, in x, y, z order. Both antenna
  positions use one orthonormal chart with a common origin and axes for the
  batch. For an Earth-fixed provider, use the chart at reception and express
  the emitting satellite's position in that chart. The lookup receives both
  epochs so the adapter can perform this alignment.
- `Lookup` may return `none` for unavailable ephemeris, clock data or
  normalization. A returned sample must be healthy, have emission in its
  half-open support interval `[validFrom, validUntil)`, and have emission at
  or before reception. `Observation.predict?` returns `none` if any check fails.

Frame and clock indices enforce agreement across typed inputs. For example, a
GPS-labelled observation cannot be used with a TAI-labelled reception, and an
Earth-fixed sample cannot be passed to an inertial receiver. Adapters must
establish that raw coordinates and clock values actually match the chosen
indices, or return `none`. Multiple constellations can share a batch after
normalization to the common coordinate and chart. Any residual inter-system
clock or hardware bias needs an explicit correction before using this model.

## Forward equation and inverse satisfaction

Write `x` for the receiver position at reception and `sᵢ` for the satellite's
position at emission in the common chart. Let `δᵣ` and `δᵢ` denote the receiver and
satellite clock biases in seconds. With `c = 299792458 m/s`, the ideal prediction
and satellite-clock-corrected observation are

```text
Pᵢ = ‖x − sᵢ‖₂ + c(δᵣ − δᵢ)
zᵢ = Pᵢ + c δᵢ = ‖x − sᵢ‖₂ + β,     β = c δᵣ.
```

`Satisfies` relates a candidate receiver position and clock bias to all measured
code values, requiring equality to a successful checked prediction for every
observation. The supplied coordinate epochs are fixed in this inverse problem.
In the ideal light-time case `‖x − sᵢ‖₂ = c(tᵣ − tᵢ)` the forward equation is also
`Pᵢ = c[(tᵣ + δᵣ) − (tᵢ + δᵢ)]`. The core checks ordering and consumes the
provided epochs. Solving for emission or validating that light-time equality
is the adapter's responsibility if its application requires it.

## Geometry and sensitivity

`corrected_difference` gives `zᵢ − zⱼ = ‖x − sᵢ‖₂ − ‖x − sⱼ‖₂`. Squaring the
individual range equalities and subtracting the reference `j` gives the
inhomogeneous row in `squared_difference`.

```text
2 [ (sᵢ − sⱼ) · x − (zᵢ − zⱼ) β ] = ‖sᵢ‖₂² − ‖sⱼ‖₂² − (zᵢ² − zⱼ²).
```

`receiver_eq_of_injective` proves uniqueness for a fixed batch and lookup when
the row map on `(x, β)` is injective. This is a full-column-rank condition on
rows built from satellite positions and corrected code. The reference row is
zero, so the condition needs at least five observations. Five observations can
still give deficient rank. Squaring produces necessary equations. A candidate
from the linear rows must still satisfy the original unsquared observations,
and the theorem gives no existence guarantee.

For two sets of already aligned positions and clock data, let
`Δrel = (δᵣ − δᵢ) − (δᵣ′ − δᵢ′)`. The reverse triangle inequality and the linear
clock term give

```text
|P − P′| ≤ ‖x − x′‖₂ + ‖s − s′‖₂ + c |Δrel|.
```

`abs_residual_sub_le` bounds the change of measurement-minus-prediction by the
same terms plus `|measured − measured′|`. These are global forward bounds on
prediction and residual. Inverse accuracy would require quantitative geometry
conditioning and an estimator specification.

## Sources and scope

- ESA Navipedia gives the code pseudorange sign convention and the positions
  at emission and reception. The phase 1 equation retains geometric range and
  relative clock bias from that model. [GNSS Basic Observables, revision 15397](https://gssc.esa.int/navipedia/index.php?title=GNSS_Basic_Observables&oldid=15397)
- ESA Navipedia describes expressing the satellite's emission position in the
  Earth-fixed chart at reception. [Satellite Coordinates Computation, revision 12177](https://gssc.esa.int/navipedia/index.php?title=Satellite_Coordinates_Computation&oldid=12177)
- IS-GPS-200N, 1 August 2022, §20.3.3.3.3.1 gives `t = t_sv − Δt_sv` and
  §20.3.4.3 gives the speed of light used here. PDF SHA-256
  `54ec544bfe7e6acd97daaa1de0ca248e5abec6b418f23c1a69991e5c7bcf749a`.
  [IS-GPS-200N](https://www.navcen.uscg.gov/sites/default/files/pdf/gps/IS-GPS-200N.pdf)

Broadcast orbit and clock evaluation, time-scale conversion, Earth orientation,
atmosphere, hardware delays, multipath, carrier phase, waveform processing and
numerical estimator implementation are outside this phase. The lookup contract
allows separate providers to define their validity and normalization.

The [correction stage](gnss-corrections.md) uses this observation and clock model
for decoded augmentation inputs.

## Checks

```sh
lake build --wfail +Silmaril.Science.GNSS.Thms +Silmaril.Science.GNSS.Tests
make check
```
