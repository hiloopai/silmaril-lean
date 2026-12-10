# Time, numerics and geography

[All projects](../README.md)

[Dates and time](#dates-and-time) ·
[Numeric libraries](#numeric-libraries) ·
[Positioning and geography](#positioning-and-geography)

## Dates and time

See also [time scales](time-scales.md), [time zone rules](time-zone-rules.md) and
[SQLite date and time functions](../databases/sqlite-datetime.md).

- **Datetime interoperability** · [Datetime contract](datetime-architecture.md) ·
  [Time falsehoods ledger](datetime-falsehoods.md) — Civil dates, nominal ticks, clock and
  zone boundaries, and checked composition with Parquet TIMESTAMP.
- **[Durations](durations.md)** — Checked fixed arithmetic, anchored Gregorian and timezone
  shifts, and clock-indexed measurement bounds.
- **[W3C Date and Time Formats](w3c-datetime.md)** — All six granularities of the 1998 W3C
  Note, lossless text and exact Gregorian and nominal UTC projections.
- **[Fast Gregorian date conversion](../fast-gregorian/README.md)** — Pinned conversion and
  clock arithmetic, source probes, and planned proofs against the existing civil-date API.

## Numeric libraries

The [IEEE 754 core](../../Ieee754Std.md) underlies
[floating-point process support](ieee754.md). See also
[linear optimization](linear-optimization.md).

- **[Binary fixed-point numbers](fixed-point.md)** — Q-format words, exact values, rounding and overflow on rescaling.
- **[libm specifications](libm.md)** — A specification lattice for C99/POSIX libm over the
  IEEE 754 model and Mathlib's reals: special cases, error bounds in ulps, correct rounding,
  glibc's documented bounds and fixed implementations (musl `sin`/`cos`); 43 `double` functions
  and the combined whole-libm problems.

## Positioning and geography

Start with [civil geodesy](geodesy.md) for coordinates and
[cell covers](geodesy-cell-cover.md) for spatial approximation. For astronomical data, see
[source coverage](astronomy-source-coverage.md),
[solar position](../../science/solar-position.md) and [lunar phase](../../science/lunar.md).

- **[Civil GNSS](gnss.md)** — Checked single-epoch pseudorange, exact differenced geometry,
  conditional receiver-state uniqueness and forward sensitivity.
