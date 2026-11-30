module

import Silmaril.Formats.W3CDateTime.Thms
meta import Silmaril.Formats.ColumnarTimestamp.Defs
meta import Silmaril.Formats.W3CDateTime.Defs
meta import Silmaril.Formats.ISO8601.UTCText.Defs

namespace Silmaril.Formats.W3CDateTime

open Numeric.Timestamp (TickUnit)
open Numeric.Gregorian (yearStart)

private meta def roundTrip (text : String) (precision : Precision) : Bool :=
  match parse? .all text with
  | none => false
  | some value => value.precision == precision && render? .all value == some text

-- The Note's examples and the four-digit, Gregorian, clock and offset boundaries.
#guard ([
    ("1997", .year), ("1997-07", .month), ("1997-07-16", .date),
    ("1997-07-16T19:20+01:00", .minute), ("1997-07-16T19:20:30+01:00", .second),
    ("1997-07-16T19:20:30.45+01:00", .fraction),
    ("1994-11-05T08:15:30-05:00", .second), ("1994-11-05T13:15:30Z", .second),
    ("0000", .year), ("9999", .year), ("0000-01", .month), ("9999-12", .month),
    ("0000-02-29", .date), ("2000-02-29", .date), ("9999-12-31", .date),
    ("0000-01-01T00:00+23:59", .minute), ("9999-12-31T23:59-23:59", .minute),
    ("2000-02-29T23:59:59Z", .second), ("1970-01-01T00:00:00+00:00", .second),
    ("1970-01-01T00:00:00-00:00", .second), ("1970-01-01T00:00:00.0Z", .fraction),
    ("1969-12-31T23:59:59.000000000000000000000000001-00:00", .fraction)] :
    List (String × Precision)).all (fun (text, precision) => roundTrip text precision) = true

#guard ([
    "", "997", "01997", "+1997", "-0001", " 1997", "１９９７", "1997\n",
    "199707", "1997-7", "1997-00", "1997-13", "1997/07", "1997-07Z",
    "1997-07-6", "1997-07-00", "1997-07-32", "1997-04-31", "1900-02-29",
    "2100-02-29", "1997-365", "1997-W29-3", "1997-07-16Z",
    "1997-07-16T19:20", "1997-07-16t19:20Z", "1997-07-16 19:20Z",
    "1997-07-16T19:20z", "1997-07-16T19:20 Z", "1997-07-16T9:20Z",
    "1997-07-16T19:2Z", "1997-07-16T1920Z", "1997-07-16T24:00Z",
    "1997-07-16T19:60Z", "1997-07-16T19:20+24:00", "1997-07-16T19:20-00:60",
    "1997-07-16T19:20+0100", "1997-07-16T19:20+1:00", "1997-07-16T19:20-01:0",
    "1997-07-16T19:20:3Z", "1997-07-16T19:20:60Z", "1997-07-16T19:20:30",
    "1997-07-16T19:20:30Zjunk", "1997-07-16T19:20.5Z", "1997-07-16T19:20:30.Z",
    "1997-07-16T19:20:30.45", "1997-07-16T19:20:30.４Z", "1997-07-16T19:20:30,45Z",
    "1997-07-16T19:20:30.4e1Z", "1997-07-16T19:20:30.4.5Z"] : List String).all
      (fun text => (parse? .all text).isNone) = true

private meta def application : Context where
  precision := fun kind => kind == .second || kind == .fraction
  fraction :=
    { minDigits := 2
      minPositive := by decide
      maxDigits := some 3
      maxAtLeastMin := by simp }
  numericOffset := false

#guard (["1970-01-01T00:00:00Z", "1970-01-01T00:00:00.01Z", "1970-01-01T00:00:00.010Z"] :
    List String).all (fun text => (parse? application text).isSome) = true

#guard (["1970", "1970-01-01T00:00Z", "1970-01-01T00:00:00+00:00", "1970-01-01T00:00:00.1Z",
    "1970-01-01T00:00:00.0100Z"] : List String).all
      (fun text => (parse? application text).isNone) = true

#guard (parse? { utcDesignator := false } "1970-01-01T00:00:00Z").isNone
#guard (parse? { utcDesignator := false } "1970-01-01T00:00:00+00:00").isSome

private meta def compareText (policy : ComparisonPolicy) (left right : String) : Option Comparison := do
  compare? policy (← parse? .all left) (← parse? .all right)

#guard compareText .samePrecision "2000" "2000-02" = none
#guard compareText .byExtent "2000" "2000-02" = some .overlaps
#guard compareText .byExtent "2000-12" "2001" = some .before
#guard compareText .byExtent "2000-02-29" "2000-02-29T00:00Z" = none
#guard compareText .byExtent "1970-01-01T01:00+01:00" "1970-01-01T00:00:59.9Z" =
    some .overlaps
#guard compareText .byExtent "1970-01-01T01:00+01:00" "1970-01-01T00:01:00Z" =
    some .before
#guard compareText .byExtent "1970-01-01T00:00:00.10Z" "1970-01-01T00:00:00.1+00:00" =
    some .same
#guard compareText .samePrecision "1970-01-01T00:00:00.10Z" "1970-01-01T00:00:00.1Z" =
    none
#guard compareText .samePrecision "1994-11-05T08:15:30-05:00" "1994-11-05T13:15:30Z" =
    some .same

#guard (parse? .all "9999").map Value.observe =
    some (.ok (.civil ⟨yearStart 9999, yearStart 10000⟩))
#guard (parse? .all "1970-02").map Value.observe = some (.ok (.civil ⟨31, 59⟩))
#guard (parse? .all "1969-12-31").map Value.observe = some (.ok (.civil ⟨-1, 0⟩))
#guard (parse? .all "1970-01-01T00:00+00:01").map Value.observe =
    some (.ok (.minute (-60)))

private meta def ticks (text : String) (unit : TickUnit) :=
  (parse? .all text).map (·.toUtcTicks unit)

#guard ticks "1970" .second = some (.error .missingOffset)
#guard ticks "1970-01" .second = some (.error .missingOffset)
#guard ticks "1970-01-01" .second = some (.error .missingOffset)
#guard ticks "1970-01-01T00:00Z" .second = some (.error .missingSecond)
#guard ticks "1970-01-01T00:00:00-00:00" .second = some (.ok ⟨0⟩)
#guard ticks "1970-01-01T00:00:00+00:00" .second = some (.ok ⟨0⟩)
#guard ticks "1970-01-01T00:00:00Z" .second = some (.ok ⟨0⟩)
#guard ticks "1969-12-31T23:59:00-00:01" .second = some (.ok ⟨0⟩)
#guard ticks "1970-01-01T00:00:59.999999999000+00:01" .nanosecond = some (.ok ⟨-1⟩)
#guard ticks "1970-01-01T00:00:59.999999999001+00:01" .nanosecond =
    some (.error .precisionLoss)
#guard ticks "1970-01-01T00:00:00.123456000000Z" .microsecond = some (.ok ⟨123456⟩)
#guard ticks "1970-01-01T00:00:00.123456000000Z" .millisecond =
    some (.error .precisionLoss)

#guard ISO8601.parse "1970-01-01T00:00:00-00:00" = .error .invalidOffset
#guard ISO8601.parse "1970-01-01T00:00:00.0000000000Z" = .error .fractionPrecision
#guard (ISO8601.UTCText.format (unit := .microsecond) ⟨-1⟩).toOption.bind
    (fun text => ticks text .microsecond) = some (.ok ⟨-1⟩)

-- The scalar descriptor takes an exact UTC point and supplies its own unit and payload guard.
private meta def parquetPayload (text : String) (unit : ColumnarTimestamp.Parquet.TimeUnit) :=
  ((ticks text .nanosecond).bind Except.toOption).map
    ((⟨unit, true⟩ : ColumnarTimestamp.Parquet.Metadata).encode)

#guard parquetPayload "1970-01-01T00:00:59.999999999000+00:01" .nanos = some (.ok (-1))
#guard parquetPayload "1970-01-01T00:00:59.999999999000+00:01" .millis =
  some (.error .precisionLoss)
#guard parquetPayload "2262-04-11T23:47:16.854775808Z" .nanos = some (.error .outOfRange)

end Silmaril.Formats.W3CDateTime
