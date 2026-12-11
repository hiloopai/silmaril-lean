module

import Silmaril.Prelude.Bytes.Digits.Defs

/-! # MessagePack timestamp extension (-1)

The wire timeline counts Unix/POSIX-like seconds from 1970-01-01 00:00:00 UTC,
with a nonnegative nanosecond offset within each second. See
`docs/projects/numerics/messagepack-timestamp.md` for the pinned specification and profile.
-/

public section

namespace Silmaril.Formats.MessagePack

/-- A normalized timestamp in the full timestamp96 domain. -/
structure Timestamp where
  seconds : Int64
  nanoseconds : Fin 1000000000
  deriving DecidableEq, Repr

/-- Check the representable range of both components, without wrapping. -/
def Timestamp.ofParts? (seconds : Int) (nanoseconds : Nat) : Option Timestamp :=
  if h : Int64.minValue.toInt ≤ seconds ∧ seconds ≤ Int64.maxValue.toInt ∧
      nanoseconds < 1000000000 then
    some ⟨Int64.ofIntLE seconds h.1 h.2.1, ⟨nanoseconds, h.2.2⟩⟩
  else none

/-- Exact offset from the wire epoch, in unbounded nanos. -/
@[expose] def Timestamp.epochNanoseconds (value : Timestamp) : Int :=
  value.seconds.toInt * 1000000000 + value.nanoseconds.val

/-- The three payload widths, named by their size in bits. -/
inductive Width where
  | timestamp32 | timestamp64 | timestamp96
  deriving DecidableEq, Repr

/-- Size of a shortest extension frame for this payload width, including its header. -/
@[expose] def Width.wireBytes : Width → Nat
  | .timestamp32 => 6
  | .timestamp64 => 10
  | .timestamp96 => 15

/-- Whether a width can represent the timestamp's components exactly. -/
@[expose] def Timestamp.Fits (value : Timestamp) : Width → Prop
  | .timestamp32 => 0 ≤ value.seconds.toInt ∧ value.seconds.toInt < 2 ^ 32 ∧ value.nanoseconds.val = 0
  | .timestamp64 => 0 ≤ value.seconds.toInt ∧ value.seconds.toInt < 2 ^ 34
  | .timestamp96 => True

instance (value : Timestamp) (width : Width) : Decidable (value.Fits width) :=
  match width with
  | .timestamp32 => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .timestamp64 => inferInstanceAs (Decidable (_ ∧ _))
  | .timestamp96 => inferInstanceAs (Decidable True)

/-- Choose the shortest recommended width. -/
def canonicalWidth (value : Timestamp) : Width :=
  if value.Fits .timestamp32 then .timestamp32
  else if value.Fits .timestamp64 then .timestamp64
  else .timestamp96

private def writeBE (width value : Nat) : List UInt8 :=
  (KBytes.unpack width value).reverse

private def readBE (bytes : List UInt8) : Nat :=
  KBytes.leVal bytes.reverse

/-- Encode one complete timestamp extension, using its shortest recommended frame. -/
def encode (value : Timestamp) : List UInt8 :=
  match canonicalWidth value with
  | .timestamp32 => 0xd6 :: 0xff :: writeBE 4 value.seconds.toInt.toNat
  | .timestamp64 =>
    let packed := value.nanoseconds.val * 2 ^ 34 + value.seconds.toInt.toNat
    0xd7 :: 0xff :: writeBE 8 packed
  | .timestamp96 =>
    0xc7 :: 12 :: 0xff :: (writeBE 4 value.nanoseconds.val ++ writeBE 8 value.seconds.toUInt64.toNat)

inductive DecodeError where
  /-- The extension header is missing, incomplete, or uses a non-extension tag. -/
  | invalidHeader
  | wrongType
  | unsupportedLength
  /-- The bytes after the header differ in count from the declared payload, including trailing data. -/
  | payloadLengthMismatch
  | invalidNanoseconds
  deriving DecidableEq, Repr

private def withNanoseconds (seconds : Int64) (nanos : Nat) : Except DecodeError Timestamp :=
  if h : nanos < 1000000000 then .ok ⟨seconds, ⟨nanos, h⟩⟩ else .error .invalidNanoseconds

private def decodeExtension (width : Nat) (type : UInt8) (payload : List UInt8) :
    Except DecodeError Timestamp :=
  if type != 0xff then .error .wrongType
  else if width != 4 && width != 8 && width != 12 then .error .unsupportedLength
  -- Looking at one byte past the width suffices to reject trailing data.
  else if (payload.take (width + 1)).length != width then .error .payloadLengthMismatch
  else match width with
    | 4 => .ok ⟨Int64.ofNat (readBE payload), 0⟩
    | 8 =>
      let packed := readBE payload
      withNanoseconds (Int64.ofNat (packed % 2 ^ 34)) (packed / 2 ^ 34)
    | _ =>
      -- `ofNat` takes the low 64 bits as a signed two's-complement word.
      withNanoseconds (Int64.ofNat (readBE (payload.drop 4))) (readBE (payload.take 4))

/-- Decode exactly one complete timestamp extension. Both wider timestamp payloads and
    variable-length extension headers are accepted when their declared width is valid. -/
def decode : List UInt8 → Except DecodeError Timestamp
  | 0xd4 :: type :: payload => decodeExtension 1 type payload
  | 0xd5 :: type :: payload => decodeExtension 2 type payload
  | 0xd6 :: type :: payload => decodeExtension 4 type payload
  | 0xd7 :: type :: payload => decodeExtension 8 type payload
  | 0xd8 :: type :: payload => decodeExtension 16 type payload
  | 0xc7 :: n :: type :: payload => decodeExtension n.toNat type payload
  | 0xc8 :: hi :: lo :: type :: payload => decodeExtension (readBE [hi, lo]) type payload
  | 0xc9 :: a :: b :: c :: d :: type :: payload => decodeExtension (readBE [a, b, c, d]) type payload
  | _ => .error .invalidHeader

end Silmaril.Formats.MessagePack
