module

import Silmaril.Formats.Parquet.Timestamp.Duration.Thms

namespace Silmaril.Formats.Parquet.Timestamp.Duration

open Numeric.Duration.Fixed

private def ns := Period.ofUnit .nanosecond
private def ms := Period.ofUnit .millisecond
private def signed := Representation.int64

example : (elapsedUTC ⟨.millis, true⟩ (-10) 12 ms signed .exact).map Value.ticks = .ok 22 := by
  rfl
example : elapsedUTC ⟨.millis, false⟩ (-10) 12 ms signed .exact = .error .localTimestamp := by
  rfl
example : elapsedUTC ⟨.nanos, true⟩ Int64.minValue Int64.maxValue ns signed .exact =
    .error (.conversion .outOfRange) := rfl
example : elapsedUTC ⟨.nanos, true⟩ 0 1 ms signed .exact =
    .error (.conversion .precisionLoss) := rfl

end Silmaril.Formats.Parquet.Timestamp.Duration
