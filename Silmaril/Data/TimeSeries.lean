module

public import Silmaril.Data.TimeSeries.Thms
public import Silmaril.Data.TimeSeries.Curves.Thms
public import Silmaril.Data.TimeSeries.CurveCandidates.Thms
public import Silmaril.Data.TimeSeries.Datetime.Thms
public import Silmaril.Data.TimeSeries.Grid.Thms
public import Silmaril.Data.TimeSeries.Kinematics.Thms
public import Silmaril.Data.TimeSeries.Operations.Thms
public import Silmaril.Data.TimeSeries.Quantization.Series.Thms
public import Silmaril.Data.TimeSeries.Relational.Thms
public import Silmaril.Data.TimeSeries.Relational.Encoding.Thms
public import Silmaril.Data.TimeSeries.Relational.Encoding.Grid.Thms
public import Silmaril.Data.TimeSeries.Sampling.Noise.Thms

/-! Public entry point for typed time-series observations, regular tick grids and gap
schedules, datetime coordinates and fixed-duration schedules, relational table encodings
(and their grid agreement laws), curve candidates, sampling, noise, finite operations,
and quantization.

Format-facing timestamp profiles stay outside this core umbrella to avoid pulling
format-heavy closures into core users; import `Silmaril.Formats.TimeSeriesTimestamp.Thms`
for Parquet, Arrow / Feather V2, Feather V1, and SQLite logical timestamp profiles, or
`Silmaril.Data.TimeSeries.Datetime.Interop.Thms` for `Formats.DatetimeInterop` scalar
projections. Use individual headers to select a smaller import closure. -/
