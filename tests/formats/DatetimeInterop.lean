module

import Silmaril.Formats.DatetimeInterop.Thms
import Silmaril.Formats.Cbor.Temporal.Thms
import Silmaril.Formats.DateInterop.Thms
import Silmaril.Formats.ISO8601.Date.Defs
meta import Silmaril.Formats.DatetimeInterop.Defs
meta import Silmaril.Formats.DateInterop.Defs
meta import Silmaril.Formats.ISO8601.Date.Defs

open Silmaril.Formats
open Silmaril.Formats.DateInterop
open Silmaril.Formats.DatetimeInterop

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def expectSome {α : Type} (label : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError label)

private def expectOk {α ε : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {repr error}")

private def checkError {α ε : Type} [DecidableEq ε] (label : String)
    (actual : Except ε α) (expected : ε) : IO Unit :=
  check label (match actual with
    | .ok _ => false
    | .error error => decide (error = expected))

private def tag0 (text : String) : List UInt8 :=
  (Cbor.Value.tag 0 (.text text.toUTF8.toList)).encode

private def checkCbor : IO Unit := do
  let appendix ← expectOk "RFC 8949 Appendix A" (Cbor.Temporal.decodeRFC3339
    [0xc0, 0x74, 0x32, 0x30, 0x31, 0x33, 0x2d, 0x30, 0x33, 0x2d, 0x32, 0x31,
      0x54, 0x32, 0x30, 0x3a, 0x30, 0x34, 0x3a, 0x30, 0x30, 0x5a])
  let appendix ← expectOk "Appendix A coordinate" (ofCbor appendix)
  check "Appendix A seconds in nanoseconds" (appendix.ticks.ticks == 1363896240000000000)

  let spelling := "1970-01-01T00:00:59.999999999000+00:01"
  let decoded ← expectOk "tag 0 text wire" (Cbor.Temporal.decodeRFC3339 (tag0 spelling))
  let projected ← expectOk "tag 0 exact decimal" (ofCbor decoded)
  let .text text := projected.source | throw (IO.userError "expected tag 0 source")
  check "tag 0 spelling" (text.spelling == spelling)
  check "tag 0 offset" (decide (text.parsed.offset = .ahead ⟨1, by decide⟩))
  check "tag 0 written precision" (text.parsed.fraction.map (·.digits.length) == some 12)
  let payload ← expectOk "tag 0 Parquet nanoseconds" (encode .nanos projected.ticks)
  check "offset crosses epoch exactly" (payload == -1 && (decode .nanos payload).ticks == -1)
  checkError "coarser unit rejects one nanosecond" (encode .micros projected.ticks) .precisionLoss

  for invalid in ["1970-01-01t00:00:00Z", "1970-01-01T00:00:00z", "1970-01-01 00:00:00Z"] do
    checkError "Atom spelling guard" (Cbor.Temporal.decodeRFC3339 (tag0 invalid)) .invalidTextSpelling
  checkError "tag 0 rejects an invalid Gregorian date"
    (Cbor.Temporal.decodeRFC3339 (tag0 "1900-02-29T00:00:00Z")) (.textParser .invalidDate)
  checkError "tag 0 rejects an invalid offset"
    (Cbor.Temporal.decodeRFC3339 (tag0 "1970-01-01T00:00:00+24:00")) (.textParser .invalidOffset)
  checkError "tag 0 rejects trailing text"
    (Cbor.Temporal.decodeRFC3339 (tag0 "1970-01-01T00:00:00Z!")) (.textParser .syntax)
  checkError "tag 0 rejects invalid UTF-8" (Cbor.Temporal.decodeRFC3339 [0xc0, 0x61, 0xff])
    .invalidUtf8

  let epoch ← expectOk "tag 1 negative half wire" (Cbor.Temporal.decodeRFC3339 [0xc1, 0xf9, 0xbe, 0])
  let epoch ← expectOk "tag 1 exact signed rational" (ofCbor epoch)
  let payload ← expectOk "tag 1 Parquet milliseconds" (encode .millis epoch.ticks)
  check "negative fraction and adjusted metadata"
    (payload == -1500 && (decode .millis payload).ticks == -1500000000 &&
      (metadata .millis).isAdjustedToUTC)
  let tenth ← expectOk "tag 1 binary64 tenth"
    (Cbor.Temporal.decodeRFC3339 [0xc1, 0xfb, 0x3f, 0xb9, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a])
  checkError "binary64 tenth has no exact nanosecond count" (ofCbor tenth) .subnanosecond
  let large ← expectOk "tag 1 maximum basic integer"
    (Cbor.Temporal.decodeRFC3339 (0xc1 :: 0x1b :: List.replicate 8 0xff))
  let large ← expectOk "tag 1 unbounded nanoseconds" (ofCbor large)
  checkError "even the coarsest Parquet count overflows" (encode .millis large.ticks) .outOfRange

private def checkRFC3339 : IO Unit := do
  let parsed ← expectOk "RFC 3339 unknown local offset" (RFC3339.parse "1970-01-01T00:00:00.000001000000-00:00")
  let projected ← expectOk "exact microsecond with trailing zeros" (ofRFC3339 parsed)
  check "UTC fields with unknown local offset"
    (decide (projected.source.offset = .unknownLocal) && projected.ticks.ticks == 1000)
  let payload ← expectOk "RFC 3339 Parquet microseconds" (encode .micros projected.ticks)
  check "one microsecond" (payload == 1 && (decode .micros payload).ticks == 1000)
  checkError "a microsecond is off the millisecond grid" (encode .millis projected.ticks) .precisionLoss

  let fine ← expectOk "RFC 3339 subnanosecond text" (RFC3339.parse "1970-01-01T00:00:00.0000000001Z")
  checkError "decimal subnanosecond" (ofRFC3339 fine) .subnanosecond
  let leap ← expectOk "tag 0 leap label syntax"
    (Cbor.Temporal.decodeRFC3339 (tag0 "2016-12-31T23:59:60Z"))
  checkError "leap label refused by nominal projection" (ofCbor leap) .leapSecond

private def checkMessagePack : IO Unit := do
  let source ← expectOk "MessagePack timestamp96 negative fraction"
    (MessagePack.decode ([0xc7, 12, 0xff, 0x3b, 0x9a, 0xc9, 0xff] ++ List.replicate 8 0xff))
  let projected := ofMessagePack source
  let payload ← expectOk "MessagePack Parquet nanos" (encode .nanos projected.ticks)
  check "signed seconds and positive fraction compose to -1 ns"
    (payload == -1 && (decode .nanos payload).ticks == -1)
  checkError "MessagePack microsecond alignment" (encode .micros projected.ticks) .precisionLoss
  let far ← expectSome "MessagePack accepts an Int64 seconds endpoint"
    (MessagePack.Timestamp.ofParts? Int64.minValue.toInt 0)
  checkError "MessagePack milliseconds overflow" (encode .millis (ofMessagePack far).ticks) .outOfRange
  let max := decode .nanos Int64.maxValue
  let min := decode .nanos Int64.minValue
  check "inclusive signed endpoints"
    ((encode .nanos max).toOption == some Int64.maxValue &&
      (encode .nanos min).toOption == some Int64.minValue)
  checkError "one nanosecond beyond upper endpoint" (encode .nanos ⟨max.ticks + 1⟩) .outOfRange
  checkError "one nanosecond below lower endpoint" (encode .nanos ⟨min.ticks - 1⟩) .outOfRange

private def checkInternetDates : IO Unit := do
  let http ← expectSome "HTTP ordinary second"
    (HttpDate.parse? .imfFixdate "Wed, 31 Dec 1969 23:59:59 GMT")
  let mail ← expectSome "mail ordinary second"
    (MailDate.parse? .modern "1 Jan 1970 00:59:59 +0100")
  let http ← expectSome "HTTP projection" (ofHttpDate? http)
  let mail ← expectSome "mail projection" (ofMailDate? mail)
  check "HTTP and mail agree across the epoch"
    ((encode .millis http.ticks).toOption == some (-1000) &&
      (encode .millis mail.ticks).toOption == some (-1000))
  let unknown ← expectSome "mail unknown local offset"
    (MailDate.parse? .modern "31 Dec 1969 23:59:59 -0000")
  let unknown ← expectSome "mail UTC fields with unknown local offset" (ofMailDate? unknown)
  check "mail retains unknown offset" (decide (unknown.source.zone = .unknownLocalOffset))
  let missing ← expectSome "mail permits omitted seconds"
    (MailDate.parse? .modern "1 Jan 1970 00:00 +0000")
  check "projection requires explicit seconds" (ofMailDate? missing).isNone

private def checkDates : IO Unit := do
  let fromWeek := (ISO8601.parseWeekDate? "2015-W53-7").bind ParquetDate.ofWeekDate?
  let fromOrdinal := (ISO8601.parseOrdinalDate? "2016-003").bind ParquetDate.ofOrdinalDate?
  let fromCivil := ParquetDate.ofCivil? ⟨2016, 1, 3⟩
  check "ISO week year differs from the Gregorian year"
    (fromWeek == some 16803 && fromWeek == fromOrdinal && fromWeek == fromCivil)
  check "DATE decoding preserves the epoch day" (fromWeek.map ParquetDate.toEpochDay == some 16803)
  check "invalid week, invalid ordinal and Int32 overflow"
    ((ParquetDate.ofWeekDate? ⟨2021, 53, 1⟩).isNone &&
      (ParquetDate.ofOrdinalDate? ⟨1900, 366⟩).isNone &&
      (ParquetDate.ofOrdinalDate? ⟨6000000, 1⟩).isNone)

public def main : IO Unit := do
  checkCbor
  checkRFC3339
  checkMessagePack
  checkInternetDates
  checkDates
  IO.println "Datetime interoperability regressions passed"
