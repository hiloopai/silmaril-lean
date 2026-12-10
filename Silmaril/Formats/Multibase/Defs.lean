module

public import Silmaril.Encoding.Base16
public import Silmaril.Formats.Base32.Defs
public import Silmaril.Formats.Base58.Defs
public import Silmaril.Formats.Base64.Defs

/-!
# Canonical multibase dispatch

The first Unicode scalar selects a case-sensitive registry entry. The selected
profile fixes the payload alphabet, case, and padding. See
`docs/projects/formats/multibase.md` for the registry pin and coverage.
-/

@[expose] public section

namespace Silmaril.Multibase

/-- Payload profiles with a checked canonical encoder and decoder. -/
inductive Profile where
  | base16 | base16Upper
  | base32 | base32Upper | base32Pad | base32PadUpper
  | base32Hex | base32HexUpper | base32HexPad | base32HexPadUpper
  | base58Btc
  | base64 | base64Pad | base64Url | base64UrlPad
  deriving DecidableEq, Repr

namespace Profile

/-- The code point that selects a supported profile. -/
def code : Profile → Char
  | .base16 => 'f'
  | .base16Upper => 'F'
  | .base32 => 'b'
  | .base32Upper => 'B'
  | .base32Pad => 'c'
  | .base32PadUpper => 'C'
  | .base32Hex => 'v'
  | .base32HexUpper => 'V'
  | .base32HexPad => 't'
  | .base32HexPadUpper => 'T'
  | .base58Btc => 'z'
  | .base64 => 'm'
  | .base64Pad => 'M'
  | .base64Url => 'u'
  | .base64UrlPad => 'U'

namespace Internal

def base32Lower : Base32.Alphabet :=
  Radix.Alphabet.ofTable (fun i => (Base32.Alphabet.std.digit i).toLower) (by decide) (by decide)

def base32HexLower : Base32.Alphabet :=
  Radix.Alphabet.ofTable (fun i => (Base32.Alphabet.hex.digit i).toLower) (by decide) (by decide)

def payloadCodec : Profile → (List UInt8 → String) × (String → Option (List UInt8))
  | .base16 => (Base16.encode .lower, Base16.decode? .lower)
  | .base16Upper => (Base16.encode .upper, Base16.decode? .upper)
  | .base32 => (Base32.encode base32Lower false, Base32.decode? base32Lower false)
  | .base32Upper => (Base32.Profile.standardUnpadded.encode, Base32.Profile.standardUnpadded.decode?)
  | .base32Pad => (Base32.encode base32Lower true, Base32.decode? base32Lower true)
  | .base32PadUpper => (Base32.Profile.standardPadded.encode, Base32.Profile.standardPadded.decode?)
  | .base32Hex => (Base32.encode base32HexLower false, Base32.decode? base32HexLower false)
  | .base32HexUpper => (Base32.Profile.hexUnpadded.encode, Base32.Profile.hexUnpadded.decode?)
  | .base32HexPad => (Base32.encode base32HexLower true, Base32.decode? base32HexLower true)
  | .base32HexPadUpper => (Base32.Profile.hexPadded.encode, Base32.Profile.hexPadded.decode?)
  | .base58Btc => (Base58.encode, Base58.decode?)
  | .base64 => (Base64.Profile.standardUnpadded.encode, Base64.Profile.standardUnpadded.decode?)
  | .base64Pad => (Base64.Profile.standardPadded.encode, Base64.Profile.standardPadded.decode?)
  | .base64Url => (Base64.Profile.urlUnpadded.encode, Base64.Profile.urlUnpadded.decode?)
  | .base64UrlPad => (Base64.Profile.urlPadded.encode, Base64.Profile.urlPadded.decode?)

end Internal

/-- Encode the payload in its canonical spelling, before adding the prefix. -/
def encodePayload (profile : Profile) : List UInt8 → String :=
  (Internal.payloadCodec profile).1

/-- Decode a canonical payload in the selected profile. -/
def decodePayload? (profile : Profile) : String → Option (List UInt8) :=
  (Internal.payloadCodec profile).2

end Profile

/-- Status vocabulary of the pinned registry. There are no deprecated rows at the pin. -/
inductive Status where
  | reserved | experimental | draft | final | deprecated
  deriving DecidableEq, Repr

/-- An assigned or reserved code point in the pinned registry. Reserved rows have no name. -/
inductive Entry where
  | supported (profile : Profile) (name : String) (status : Status)
  | unsupported (code : Char) (name : Option String) (status : Status)
  deriving DecidableEq, Repr

/-- The code point for a registry entry. -/
def Entry.code : Entry → Char
  | .supported profile _ _ => profile.code
  | .unsupported code _ _ => code

/-- Prefix identifiers, encoding names and statuses from the pinned machine registry,
in code point order. -/
def registry : List Entry :=
  [ .unsupported '\x00' none .reserved
  , .unsupported '/' none .reserved
  , .unsupported '0' (some "base2") .experimental
  , .unsupported '1' none .reserved
  , .unsupported '7' (some "base8") .draft
  , .unsupported '9' (some "base10") .draft
  , .supported .base32Upper "base32upper" .final
  , .supported .base32PadUpper "base32padupper" .draft
  , .supported .base16Upper "base16upper" .final
  , .unsupported 'K' (some "base36upper") .draft
  , .supported .base64Pad "base64pad" .experimental
  , .unsupported 'Q' none .reserved
  , .unsupported 'R' (some "base45") .draft
  , .supported .base32HexPadUpper "base32hexpadupper" .experimental
  , .supported .base64UrlPad "base64urlpad" .final
  , .supported .base32HexUpper "base32hexupper" .experimental
  , .unsupported 'Z' (some "base58flickr") .experimental
  , .supported .base32 "base32" .final
  , .supported .base32Pad "base32pad" .draft
  , .supported .base16 "base16" .final
  , .unsupported 'h' (some "base32z") .draft
  , .unsupported 'k' (some "base36") .draft
  , .supported .base64 "base64" .final
  , .unsupported 'p' (some "proquint") .experimental
  , .supported .base32HexPad "base32hexpad" .experimental
  , .supported .base64Url "base64url" .final
  , .supported .base32Hex "base32hex" .experimental
  , .supported .base58Btc "base58btc" .final
  , .unsupported '🚀' (some "base256emoji") .experimental
  ]

/-- Resolve a code point against the pinned registry, including reserved entries. -/
def lookup (code : Char) : Option Entry :=
  registry.find? (fun entry => entry.code == code)

/-- A failure resolving the prefix or decoding the selected canonical payload. -/
inductive DecodeError where
  | missingPrefix
  | unknownPrefix (code : Char)
  | unsupportedPrefix (code : Char)
  | malformedPayload (profile : Profile)
  deriving DecidableEq, Repr

/-- Encode bytes with one prefix code point followed by the canonical payload. -/
def encode (profile : Profile) (bytes : List UInt8) : String :=
  String.singleton profile.code ++ profile.encodePayload bytes

/-- Resolve the first code point, then decode the entire remaining payload in its profile. -/
def decode (text : String) : Except DecodeError (Profile × List UInt8) :=
  match text.toList with
  | [] => .error .missingPrefix
  | code :: payload =>
    match lookup code with
    | none => .error (.unknownPrefix code)
    | some (.unsupported ..) => .error (.unsupportedPrefix code)
    | some (.supported profile ..) =>
      match profile.decodePayload? (String.ofList payload) with
      | none => .error (.malformedPayload profile)
      | some bytes => .ok (profile, bytes)

end Silmaril.Multibase
