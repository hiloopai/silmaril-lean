module

import Silmaril.Formats.Cbor.Temporal.Defs
import Silmaril.Formats.Cbor.Deterministic.Defs
meta import Silmaril.Formats.Cbor.Temporal.Defs
meta import Silmaril.Formats.Cbor.Deterministic.Defs

open Silmaril.Formats.Cbor
open Silmaril.Formats.Cbor.Temporal

private inductive FixtureError where
  | outsideProfile
  deriving DecidableEq

private def appendixDateTime : String := "2013-03-21T20:04:00Z"
private def offsetDateTime : String := "1996-12-19T16:39:57-08:00"

-- A fixture callback for the handoff. The project parser can use this same API.
private def fixtureParser : DateTimeParser Nat FixtureError
  | "2013-03-21T20:04:00Z" => .ok 1
  | "1996-12-19T16:39:57-08:00" => .ok 2
  | _ => .error .outsideProfile

private def keepText : DateTimeParser String FixtureError := Except.ok

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

private def checkResult {α ε : Type} [DecidableEq α] [DecidableEq ε]
    (label : String) (actual expected : Except ε α) : IO Unit :=
  check (match actual, expected with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => decide (a = b)
    | _, _ => false) label

private def checkEpoch (label : String) (wire : List UInt8) (seconds : Rat) : IO Unit :=
  checkResult label (Temporal.decode fixtureParser wire) (.ok (.epoch ⟨seconds⟩))

public def main : IO Unit := do
  -- RFC 8949 Appendix A. Compare the decoded values with exact expectations.
  checkResult "Appendix A tag 0"
    (Temporal.decode fixtureParser [0xc0, 0x74, 0x32, 0x30, 0x31, 0x33, 0x2d, 0x30,
      0x33, 0x2d, 0x32, 0x31, 0x54, 0x32, 0x30, 0x3a, 0x30, 0x34, 0x3a, 0x30, 0x30, 0x5a])
    (.ok (.text ⟨appendixDateTime, 1⟩))
  checkEpoch "Appendix A integer" [0xc1, 0x1a, 0x51, 0x4b, 0x67, 0xb0] 1363896240
  checkEpoch "Appendix A double" [0xc1, 0xfb, 0x41, 0xd4, 0x52, 0xd9, 0xec, 0x20, 0, 0]
    (2727792481 / 2)

  -- RFC 8949 §§3.1, 3.3, 3.4.2 and IEEE 754-2019 §3.4, Table 3.5.
  checkEpoch "negative one" [0xc1, 0x20] (-1)
  checkEpoch "smallest CBOR basic integer" (0xc1 :: 0x3b :: List.replicate 8 0xff) (-(2 ^ 64))
  checkEpoch "largest CBOR basic integer" (0xc1 :: 0x1b :: List.replicate 8 0xff) (2 ^ 64 - 1)
  checkEpoch "negative half fraction" [0xc1, 0xf9, 0xbe, 0] (-3 / 2)
  checkEpoch "negative single fraction" [0xc1, 0xfa, 0xbf, 0xc0, 0, 0] (-3 / 2)
  checkEpoch "negative double fraction" [0xc1, 0xfb, 0xbf, 0xf8, 0, 0, 0, 0, 0, 0] (-3 / 2)
  checkEpoch "half subnormal" [0xc1, 0xf9, 0, 1] (1 / 2 ^ 24)
  checkEpoch "single subnormal" [0xc1, 0xfa, 0, 0, 0, 1] (1 / 2 ^ 149)
  checkEpoch "double subnormal" (0xc1 :: 0xfb :: List.replicate 7 0 ++ [1]) (1 / 2 ^ 1074)
  checkEpoch "negative zero" [0xc1, 0xf9, 0x80, 0] 0
  checkResult "non-finite infinity" (Temporal.decode fixtureParser [0xc1, 0xf9, 0x7c, 0])
    (.error (.epoch .nonFinite))
  checkResult "non-finite NaN" (Temporal.decode fixtureParser [0xc1, 0xfa, 0x7f, 0xc0, 0, 1])
    (.error (.epoch .nonFinite))
  checkResult "oversized integer" (parseEpoch (.uint (2 ^ 64))) (.error .integerArgumentOutOfRange)
  checkResult "invalid raw float width" (parseEpoch (.float 3 0)) (.error (.unsupportedFloatWidth 3))
  checkResult "invalid raw float bits" (parseEpoch (.float 2 65536)) (.error .floatBitsOutOfRange)
  checkResult "nested bignum" (Temporal.decode fixtureParser [0xc1, 0xc2, 0x41, 5])
    (.error (.epoch .expectedNumber))

  -- RFC 3339 §5.8 supplies the offset example. Other spellings probe
  -- RFC 4287 §3.3 and parser error forwarding.
  checkResult "explicit offset survives the parser handoff"
    (Temporal.decode fixtureParser (Value.tag 0 (.text offsetDateTime.toUTF8.toList)).encode)
    (.ok (.text ⟨offsetDateTime, 2⟩))
  for spelling in ["2013-03-21t20:04:00Z", "2013-03-21T20:04:00z", "2013-03-21 20:04:00Z"] do
    checkResult s!"forbidden spelling {spelling}"
      (interpret keepText (.tag 0 (.text spelling.toUTF8.toList))) (.error .invalidTextSpelling)
  checkResult "RFC 4287 fraction delegated"
    (interpret fixtureParser (.tag 0 (.text "2003-12-13T18:30:02.25Z".toUTF8.toList)))
    (.error (.textParser .outsideProfile))
  checkResult "invalid UTF-8" (Temporal.decode keepText [0xc0, 0x61, 0xff]) (.error .invalidUtf8)
  checkResult "tag 0 needs text" (Temporal.decode keepText [0xc0, 0x40]) (.error .expectedText)

  let epochHead : List UInt8 := [0xd8, 0x01, 0x18, 0x00]
  let wrongPayload : List UInt8 := [0xc1, 0xf6]
  let profile : Deterministic.DetProfile := ⟨Deterministic.FloatRule.none, true⟩
  checkEpoch "non-preferred tag and integer heads" epochHead 0
  check (Deterministic.check profile [0xc1, 0] && !Deterministic.check profile epochHead)
    "the spelling can fail the deterministic profile"
  check (Deterministic.check profile wrongPayload) "deterministic spelling of tag 1 with null"
  checkResult "deterministic tag 1 with null is invalid" (Temporal.decode fixtureParser wrongPayload)
    (.error (.epoch .expectedNumber))
  checkResult "chunked tag 0"
    (Temporal.decode fixtureParser ([0xc0, 0x7f, 0x74] ++ appendixDateTime.toUTF8.toList ++ [0xff]))
    (.error .unsupportedWireEncoding)
  checkResult "trailing item" (Temporal.decode keepText [0xc1, 0, 0]) (.error .malformedWire)
  checkResult "untagged integer" (Temporal.decode keepText [0]) (.error .expectedTag)
  checkResult "date-only tag 100" (Temporal.decode keepText [0xd8, 100, 0])
    (.error (.unsupportedTag 100))
  -- RFC 9581 §3.1, extended time with base key 1 and argument 0.
  checkResult "extended time tag 1001" (Temporal.decode keepText [0xd9, 3, 0xe9, 0xa1, 1, 0])
    (.error (.unsupportedTag 1001))

  -- 0x3fb999999999999a is 3602879701896397 / 2^55, just above 0.1.
  checkEpoch "exact binary64 tenth" [0xc1, 0xfb, 0x3f, 0xb9, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a]
    (3602879701896397 / 2 ^ 55)
  let nanos bits := (parseEpoch (.float 8 bits)).toOption.bind EpochSeconds.exactNanoseconds?
  check (nanos 0x3fb999999999999a == none) "reject inexact integer nanoseconds"
  check (nanos 0xbff8000000000000 == some (-1500000000)) "negative exact integer nanoseconds"
  let large := (parseEpoch (.uint (2 ^ 64 - 1))).toOption.bind EpochSeconds.exactNanoseconds?
  check (large == some ((2 ^ 64 - 1) * 1000000000)) "nanosecond conversion is unbounded"
  IO.println "CBOR temporal regressions passed"
