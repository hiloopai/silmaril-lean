module

public import Silmaril.Prelude.Bytes.Literal.Syntax
public meta import Silmaril.Formats.Multibase.Defs

/-! Scoped literals for canonical base encodings. Open `Silmaril.EncodedBytes` to use these
forms. See `docs/encoded-byte-literals.md` for the exact profiles and examples. -/

@[expose] public section

namespace Silmaril.EncodedBytes

open Lean Elab Term Parser Multibase

/-- Match only encoded byte literal prefixes directly adjacent to the string.
The specific forms take precedence over generic identifier-plus-string notation. -/
@[scoped term_parser high] meta def encodedLit := leading_parser:maxPrec
  atomic ((nonReservedSymbol "b16" true <|> nonReservedSymbol "b16upper" true <|>
    nonReservedSymbol "b32" true <|> nonReservedSymbol "b32nopad" true <|>
    nonReservedSymbol "b32hex" true <|> nonReservedSymbol "b32hexnopad" true <|>
    nonReservedSymbol "b58" true <|>
    nonReservedSymbol "b64" true <|> nonReservedSymbol "b64nopad" true <|>
    nonReservedSymbol "b64url" true <|> nonReservedSymbol "b64urlpad" true <|>
    nonReservedSymbol "mb" true) >> checkNoWsBefore >> strLit)

private meta def literalProfile : String → Option Profile
  | "b16" => some .base16
  | "b16upper" => some .base16Upper
  | "b32" => some .base32PadUpper
  | "b32nopad" => some .base32Upper
  | "b32hex" => some .base32HexPadUpper
  | "b32hexnopad" => some .base32HexUpper
  | "b58" => some .base58Btc
  | "b64" => some .base64Pad
  | "b64nopad" => some .base64
  | "b64url" => some .base64Url
  | "b64urlpad" => some .base64UrlPad
  | _ => none

/-- Attempt a strictly decoded diagnostic candidate with zero unused bits in the last digit. -/
private meta def decodeWithZeroTail? (bits : Nat)
    (value? : Char → Option (Fin (2 ^ bits))) (digit : Fin (2 ^ bits) → Char)
    (decode? : String → Option (List UInt8)) (text : String) : Option (List UInt8) := do
  let (padding, digits) := text.toList.reverse.span (· == '=')
  let last :: rest := digits | none
  let value ← value? last
  let unused := Radix.Alphabet.padBits bits (bits * digits.length / 8)
  let low := value.val % (2 ^ unused)
  if low == 0 then none
  else
    let last := digit ⟨value.val - low, Nat.lt_of_le_of_lt (Nat.sub_le ..) value.isLt⟩
    decode? (String.ofList ((last :: rest).reverse ++ padding))

/-- Recognize case, padding and unused-bit aliases for diagnostics after strict rejection. -/
private meta def decodeAlias? (profile : Profile) (payload : String) : Option (List UInt8) :=
  let base32 (alphabet : Base32.Alphabet) :=
    let upper := String.ofList (payload.toList.map Char.toUpper)
    let decode? := Base32.decodeOptionalPadding? alphabet
    decode? upper <|> decodeWithZeroTail? 5 alphabet.value? alphabet.digit decode? upper
  let base64 (alphabet : Base64.Alphabet) :=
    let decode? := Base64.decodeOptionalPadding? alphabet
    decode? payload <|> decodeWithZeroTail? 6 alphabet.value? alphabet.digit decode? payload
  match profile with
  | .base16 | .base16Upper => Base16.decodeAnyCase? payload
  | .base32 | .base32Upper | .base32Pad | .base32PadUpper => base32 .std
  | .base32Hex | .base32HexUpper | .base32HexPad | .base32HexPadUpper => base32 .hex
  | .base58Btc => none
  | .base64 | .base64Pad => base64 .std
  | .base64Url | .base64UrlPad => base64 .url

private meta def payloadError (profile : Profile) (payload : String) (prefixed : Bool) :
    MessageData :=
  let name := match lookup profile.code with
    | some (.supported _ name _) => name
    | _ => toString profile.code
  match decodeAlias? profile payload with
  | some bytes =>
    let canonical := if prefixed then encode profile bytes else profile.encodePayload bytes
    m!"noncanonical {name} payload, use {repr canonical}"
  | none =>
    let expected := match profile with
      | .base16 => "pairs of lowercase hex digits"
      | .base16Upper => "pairs of uppercase hex digits"
      | .base58Btc => "raw Bitcoin Base58 digits"
      | _ => "the canonical alphabet, length and padding"
    m!"malformed {name} payload, expected {expected}"

private meta def multibaseError (text : String) : DecodeError → MessageData
  | .missingPrefix => m!"missing multibase prefix in empty literal"
  | .unknownPrefix code => m!"unknown multibase prefix {repr code}"
  | .unsupportedPrefix code =>
    match lookup code with
    | some (.unsupported _ (some name) _) => m!"unsupported multibase prefix {repr code} ({name})"
    | _ => m!"unsupported multibase prefix {repr code} (reserved)"
  | .malformedPayload profile => payloadError profile (text.drop 1).toString true

/-- Decode with the production pure API and elaborate the resulting concrete bytes. -/
@[term_elab encodedLit]
meta def elabEncodedLit : TermElab := fun stx expectedType? => do
  let head := stx[0].getAtomVal
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  let bytes ←
    if head == "mb" then
      match decode text with
      | .ok (_, bytes) => pure bytes
      | .error err => throwErrorAt lit (multibaseError text err)
    else
      let some profile := literalProfile head | throwUnsupportedSyntax
      match profile.decodePayload? text with
      | some bytes => pure bytes
      | none => throwErrorAt lit (payloadError profile text false)
  withRef lit <| ByteLiteral.elabBytes bytes expectedType?

end Silmaril.EncodedBytes
