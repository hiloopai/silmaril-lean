module

/-!
# Strict RFC 3629 UTF-8 decoding for JSON Pointer

Self-contained strict UTF-8 decoder/encoder over `ByteArray` and `List UInt8`,
implementing Table 3-7 of the Unicode Standard (RFC 3629 §4).

Rejects:
* stray continuation bytes (`0x80..0xBF`),
* overlong encodings (`0xC0..0xC1`, `0xE0 80..9F`, `0xF0 80..8F`),
* UTF-16 surrogates (`U+D800..U+DFFF`, i.e. `0xED A0..BF`),
* code points above `U+10FFFF` (`0xF4 90..BF`, `0xF5..0xFF`),
* truncated multi-byte sequences and invalid continuation bytes.

Does not strip a leading byte-order mark (`U+FEFF`, `0xEF 0xBB 0xBF`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

/-- Strict RFC 3629 UTF-8 decoding errors with byte offset. -/
inductive Utf8Error where
  | unexpectedContinuation (offset : Nat) (byte : UInt8)
  | overlong (offset : Nat)
  | surrogate (offset : Nat) (codePoint : Nat)
  | outOfRange (offset : Nat) (codePoint : Nat)
  | truncated (offset : Nat)
  | invalidContinuation (offset : Nat) (byte : UInt8)
  | invalidLeadByte (offset : Nat) (byte : UInt8)
  deriving DecidableEq, BEq, Repr

namespace Utf8

/-- True iff `b` is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isCont (b : UInt8) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

/-- Decode a list of bytes as strict RFC 3629 UTF-8 into Unicode scalar values. -/
def decodeListAux (offset : Nat) (acc : List Char) : List UInt8 → Except Utf8Error (List Char)
  | [] => .ok acc.reverse
  | b0 :: rest =>
    if b0 ≤ 0x7F then
      decodeListAux (offset + 1) (Char.ofNat b0.toNat :: acc) rest
    else if b0 ≤ 0xBF then
      .error (.unexpectedContinuation offset b0)
    else if b0 ≤ 0xC1 then
      .error (.overlong offset)
    else if b0 ≤ 0xDF then
      match rest with
      | b1 :: rest' =>
        if !isCont b1 then
          .error (.invalidContinuation (offset + 1) b1)
        else
          let cp := ((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
          decodeListAux (offset + 2) (Char.ofNat cp :: acc) rest'
      | [] => .error (.truncated offset)
    else if b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        if !isCont b1 then
          .error (.invalidContinuation (offset + 1) b1)
        else if !isCont b2 then
          .error (.invalidContinuation (offset + 2) b2)
        else
          let cp :=
            ((b0.toNat &&& 0x0F) <<< 12) |||
            ((b1.toNat &&& 0x3F) <<< 6) |||
            (b2.toNat &&& 0x3F)
          if b0 == 0xE0 && b1 < 0xA0 then
            .error (.overlong offset)
          else if b0 == 0xED && b1 ≥ 0xA0 then
            .error (.surrogate offset cp)
          else
            decodeListAux (offset + 3) (Char.ofNat cp :: acc) rest'
      | _ => .error (.truncated offset)
    else if b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        if !isCont b1 then
          .error (.invalidContinuation (offset + 1) b1)
        else if !isCont b2 then
          .error (.invalidContinuation (offset + 2) b2)
        else if !isCont b3 then
          .error (.invalidContinuation (offset + 3) b3)
        else
          let cp :=
            ((b0.toNat &&& 0x07) <<< 18) |||
            ((b1.toNat &&& 0x3F) <<< 12) |||
            ((b2.toNat &&& 0x3F) <<< 6) |||
            (b3.toNat &&& 0x3F)
          if b0 == 0xF0 && b1 < 0x90 then
            .error (.overlong offset)
          else if b0 == 0xF4 && b1 ≥ 0x90 then
            .error (.outOfRange offset cp)
          else
            decodeListAux (offset + 4) (Char.ofNat cp :: acc) rest'
      | _ => .error (.truncated offset)
    else
      .error (.invalidLeadByte offset b0)

/-- Decode a list of bytes as strict RFC 3629 UTF-8 into a `String`. -/
def decodeList (bytes : List UInt8) : Except Utf8Error String :=
  String.ofList <$> decodeListAux 0 [] bytes

/-- Decode a `ByteArray` as strict RFC 3629 UTF-8 into a `String`. -/
def decode (bytes : ByteArray) : Except Utf8Error String :=
  decodeList bytes.data.toList

/-- Encode a `String` into its UTF-8 byte list (kernel-reducible via `String.utf8EncodeChar`). -/
def encodeList (s : String) : List UInt8 :=
  s.toList.flatMap String.utf8EncodeChar

/-- Encode a `String` into its UTF-8 `ByteArray`. -/
def encode (s : String) : ByteArray :=
  ByteArray.mk (encodeList s).toArray

end Utf8

end Silmaril.Formats.JsonPointer
