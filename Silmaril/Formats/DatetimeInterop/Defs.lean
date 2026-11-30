module

public import Silmaril.Formats.Cbor.Temporal.Defs
public import Silmaril.Formats.ColumnarTimestamp.Defs
public import Silmaril.Formats.HttpDate.Defs
public import Silmaril.Formats.MailDate.Defs
public import Silmaril.Formats.MessagePack.Defs

/-! # Exact nominal Unix timestamps from datetime profiles

The projection retains source information alongside the coordinate. The
adjusted Parquet scalar stores only that coordinate at a selected unit.
-/

public section

namespace Silmaril.Formats.DatetimeInterop

open Silmaril.Numeric.Timestamp
open ColumnarTimestamp.Parquet (Metadata TimeUnit)

abbrev Nanoseconds := Ticks .utcInstant .nanosecond

/-- The source fields remain available after projection, including any offset
marker, original spelling, or fractional precision carried by the source. -/
structure Projection (α : Type) where
  source : α
  ticks : Nanoseconds
  deriving DecidableEq, Repr

inductive ProjectionError where
  | leapSecond
  | subnanosecond
  deriving DecidableEq, Repr

private def wholeSeconds (seconds : Int) : Nanoseconds :=
  (⟨seconds⟩ : Ticks .utcInstant .second).denote

private def fractionNanoseconds (fraction : RFC3339.Fraction) : Except ProjectionError Int :=
  let denominator : Nat := 10 ^ fraction.digits.length
  let scaled := fraction.coefficient * 1000000000
  if scaled % denominator = 0 then .ok (scaled / denominator : Nat)
  else .error .subnanosecond

/-- Project an ordinary second after applying the parsed offset. Under RFC 3339
§4.3, `-00:00` gives UTC fields and retains its unknown local-offset marker. -/
def ofRFC3339 (source : RFC3339.DateTime) :
    Except ProjectionError (Projection RFC3339.DateTime) := do
  if source.second.val = 60 then throw .leapSecond
  let fraction ← match source.fraction with
    | none => pure 0
    | some digits => fractionNanoseconds digits
  let seconds := source.utcMinute * 60 + source.second.val
  return ⟨source, ⟨(wholeSeconds seconds).ticks + fraction⟩⟩

/-- Interpret tag 0 on the ordinary-second profile and tag 1 as exact rational
seconds. This profile adopts signed nominal Unix coordinates before the epoch,
where RFC 8949 leaves the civil-time convention to the application. -/
def ofCbor (source : Cbor.Temporal.DateTime RFC3339.DateTime) :
    Except ProjectionError (Projection (Cbor.Temporal.DateTime RFC3339.DateTime)) := do
  let ticks ← match source with
    | .text value => (ofRFC3339 value.parsed).map Projection.ticks
    | .epoch value =>
      match value.exactNanoseconds? with
      | some nanos => .ok ⟨nanos⟩
      | none => .error .subnanosecond
  return ⟨source, ticks⟩

def ofMessagePack (source : MessagePack.Timestamp) : Projection MessagePack.Timestamp :=
  ⟨source, ⟨source.epochNanoseconds⟩⟩

/-- Project a validated ordinary second after HTTP profile resolution. -/
def ofHttpDate? (source : HttpDate.UtcDateTime) : Option (Projection HttpDate.UtcDateTime) :=
  source.nominalSecond?.map fun seconds => ⟨source, wholeSeconds seconds⟩

/-- Require an explicitly stated ordinary second and retain the mail zone evidence. -/
def ofMailDate? (source : MailDate.DateTime) : Option (Projection MailDate.DateTime) :=
  source.nominalUtcSecond?.map fun seconds => ⟨source, wholeSeconds seconds⟩

/-- The modern Parquet annotation used by this bridge. -/
@[expose] def metadata (unit : TimeUnit) : Metadata := ⟨unit, true⟩

/-- Check target alignment, then signed INT64 range. -/
@[expose] def encode (unit : TimeUnit) (value : Nanoseconds) : Except ConversionError Int64 :=
  (metadata unit).encode value

/-- Recover the unbounded nominal Unix nanosecond coordinate under this annotation. -/
@[expose] def decode (unit : TimeUnit) (payload : Int64) : Nanoseconds :=
  ((metadata unit).decode payload).denote

end Silmaril.Formats.DatetimeInterop
