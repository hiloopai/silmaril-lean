module

public import Silmaril.Formats.Cbor.Value.Defs
public import Silmaril.Formats.RFC3339.Defs
public import Silmaril.Numeric.Ieee754

/-! # CBOR standard date/time tags

RFC 8949 §§3.4.1–2 over `Cbor.Value`. Tag 0 delegates RFC 3339 parsing to a
caller-supplied parser, with an RFC 4287 spelling guard. The RFC 3339 entry
points below supply the project's uppercase parser. Tag 1 interprets
basic integers and finite IEEE 754 values as exact signed epoch seconds.
See `docs/projects/formats/cbor-temporal-tags.md` for the parser contract, wire
profile and interop boundaries.
-/

@[expose] public section

namespace Silmaril.Formats.Cbor.Temporal

open Silmaril.Numeric

/-- Exact numeric offset in seconds from 1970-01-01T00:00:00Z. For negative
values RFC 8949 leaves the civil-time convention to the application. -/
structure EpochSeconds where
  seconds : Rat
  deriving DecidableEq, Repr

/-- Unbounded integer nanoseconds on the same epoch scale, when exactly
representable. The target range and pre-epoch policy are caller choices. -/
def EpochSeconds.exactNanoseconds? (epoch : EpochSeconds) : Option Int :=
  let scaled := epoch.seconds * 1000000000
  if scaled.den = 1 then some scaled.num else none

inductive EpochError where
  | expectedNumber
  | integerArgumentOutOfRange
  | unsupportedFloatWidth (width : Nat)
  | floatBitsOutOfRange
  /-- RFC 8949 leaves non-finite semantics to the application. -/
  | nonFinite
  deriving DecidableEq, Repr

/-- Exponent bits, trailing significand bits, and bias by CBOR float width in
bytes (RFC 8949 §3.3, IEEE Std 754-2019 §3.4 and Table 3.5). -/
def floatParameters : Nat → Option (Nat × Nat × Int)
  | 2 => some (5, 10, 15)
  | 4 => some (Ieee754.binary32ExponentBits, Ieee754.binary32SignificandBits, Ieee754.binary32Bias)
  | 8 => some (Ieee754.binary64ExponentBits, Ieee754.binary64SignificandBits, Ieee754.binary64Bias)
  | _ => none

/-- Interpret unwrapped tag 1 content. The checks on raw arguments also cover
values constructed directly in Lean. Both float zeros denote zero seconds.
The input `Value` retains the sign bit and the encoded width. -/
def parseEpoch : Value → Except EpochError EpochSeconds
  | .uint n => if n < 2 ^ 64 then .ok ⟨(Int.ofNat n : Rat)⟩
      else .error .integerArgumentOutOfRange
  | .nint n => if n < 2 ^ 64 then .ok ⟨(Int.negSucc n : Rat)⟩
      else .error .integerArgumentOutOfRange
  | .float width bits =>
    match floatParameters width with
    | none => .error (.unsupportedFloatWidth width)
    | some (w, t, bias) =>
      if bits < 256 ^ width then
        match Ieee754.finiteValue w t bias (Ieee754.decode w t bits) with
        | some s => .ok ⟨s⟩
        | none => .error .nonFinite
      else .error .floatBitsOutOfRange
  | _ => .error .expectedNumber

/-- The caller supplies a whole-input RFC 3339 §5.6 `date-time` parser.
The parser determines calendar and leap-second admission and can distinguish
invalid text from valid text outside its supported profile in `ε`. -/
abbrev DateTimeParser (α ε : Type) := String → Except ε α

/-- The parsed result and the original UTF-8 spelling, including its offset
and fractional second spelling. -/
structure DateTimeText (α : Type) where
  spelling : String
  parsed : α
  deriving DecidableEq, Repr

inductive DateTime (α : Type) where
  | text (value : DateTimeText α)
  | epoch (value : EpochSeconds)
  deriving DecidableEq, Repr

inductive Error (ε : Type) where
  | expectedTag
  | unsupportedTag (tag : Nat)
  | expectedText
  | invalidUtf8
  | invalidTextSpelling
  | textParser (error : ε)
  | epoch (error : EpochError)
  | malformedWire
  | unsupportedWireEncoding
  deriving DecidableEq, Repr

/-- Pre-filter for RFC 4287 §3.3. The full date-time grammar and semantic
checks are the supplied parser's responsibility. -/
def dateTimeSpellingOk (text : String) : Bool :=
  text.toList.all fun c => c.toNat < 128 && c != 't' && c != 'z' && c != ' '

/-- Interpret one outer tag, independent of preferred serialization. -/
def interpret {α ε : Type} (parse : DateTimeParser α ε) : Value → Except (Error ε) (DateTime α)
  | .tag 0 (.text bytes) => do
    let some text := String.fromUTF8? bytes.toByteArray | .error .invalidUtf8
    if !dateTimeSpellingOk text then .error .invalidTextSpelling else
    let value ← (parse text).mapError Error.textParser
    return .text ⟨text, value⟩
  | .tag 0 _ => .error .expectedText
  | .tag 1 content => (parseEpoch content).mapError Error.epoch |>.map DateTime.epoch
  | .tag tag _ => .error (.unsupportedTag tag)
  | _ => .error .expectedTag

/-- Interpret one whole wire item via the existing definite-length CBOR value
codec. A well-formed encoding outside that codec (e.g. chunked text) reports
`unsupportedWireEncoding`. Non-preferred heads are accepted. -/
def decode {α ε : Type} (parse : DateTimeParser α ε) (bytes : List UInt8) :
    Except (Error ε) (DateTime α) :=
  match Cbor.decode bytes with
  | some v => interpret parse v
  | none => if isWellFormed bytes then .error .unsupportedWireEncoding else .error .malformedWire

/-- Interpret the CBOR standard datetime tags with the Atom spelling profile
and the RFC 3339 parser. Leap-second labels remain subject to caller policy. -/
def interpretRFC3339 (value : Value) : Except (Error RFC3339.Error) (DateTime RFC3339.DateTime) :=
  interpret RFC3339.parseUppercase value

/-- Decode one whole CBOR datetime tag using the project's RFC 3339 parser. -/
def decodeRFC3339 (bytes : List UInt8) : Except (Error RFC3339.Error) (DateTime RFC3339.DateTime) :=
  decode RFC3339.parseUppercase bytes

end Silmaril.Formats.Cbor.Temporal
