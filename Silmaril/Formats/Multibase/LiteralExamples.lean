module

import Silmaril.Formats.Multibase.Syntax
import Silmaril.Formats.Multibase.Defs
public meta import Lean.Elab.Command

namespace EncodedByteCookbook

section Literals

open scoped Silmaril.EncodedBytes Silmaril.ByteLiteral

example : (b16"00fbff" : ByteArray).data.toList = [0x00, 0xfb, 0xff] := rfl
example : (b32"AD576===" : List UInt8) = b"\x00\xFB\xFF" := rfl
example : (b58"1LBG" : Silmaril.KBytes) = Silmaril.KBytes.leaf 3 0xfffb00 := rfl
example : (b64"APv/" : {t : Silmaril.KBytes // t.wf = true}).1 =
    Silmaril.KBytes.leaf 3 0xfffb00 := rfl
example : mb"uAPv_".size = 3 := rfl

example : (b16upper"FBFF" : List UInt8) = [0xfb, 0xff] := rfl
example : (b32nopad"AD576" : List UInt8) = [0x00, 0xfb, 0xff] := rfl
example : (b32hex"03TVU===" : List UInt8) = [0x00, 0xfb, 0xff] := rfl
example : (b32hexnopad"03TVU" : List UInt8) = [0x00, 0xfb, 0xff] := rfl

example : (b64"+/8=" : List UInt8) = [0xfb, 0xff] := rfl
example : (b64nopad"+/8" : List UInt8) = [0xfb, 0xff] := rfl
example : (b64url"-_8" : List UInt8) = [0xfb, 0xff] := rfl
example : (b64urlpad"-_8=" : List UInt8) = [0xfb, 0xff] := rfl

example : (b58"11LBG" : List UInt8) = [0, 0, 0xfb, 0xff] := rfl
example : (b16"" : List UInt8) = [] := rfl
example : (b32"" : List UInt8) = [] := rfl
example : (b58"" : List UInt8) = [] := rfl
example : (b64"" : List UInt8) = [] := rfl
example : (mb"z" : List UInt8) = [] := rfl

private def poly {α : Type} [Silmaril.BytesLike α] [Silmaril.ByteLiteral.OfBytes α] : α :=
  mb"f00fbff"

example : (poly : List UInt8) = [0x00, 0xfb, 0xff] := rfl
example : (let bytes := b16"00fbff"; Silmaril.KBytes.len bytes) = 3 := rfl
example : (b16"\x30\x30" : List UInt8) = [0] := rfl
example (b16 : String → Nat) : b16 "00fbff" = b16 ("00fbff" : String) := rfl

open Silmaril.Multibase in
private def prefixed : List (Profile × String × List UInt8) :=
  [ (.base16, "ffbff", mb"ffbff"), (.base16Upper, "FFBFF", mb"FFBFF")
  , (.base32, "b7p7q", mb"b7p7q"), (.base32Upper, "B7P7Q", mb"B7P7Q")
  , (.base32Pad, "c7p7q====", mb"c7p7q===="), (.base32PadUpper, "C7P7Q====", mb"C7P7Q====")
  , (.base32Hex, "vvfvg", mb"vvfvg"), (.base32HexUpper, "VVFVG", mb"VVFVG")
  , (.base32HexPad, "tvfvg====", mb"tvfvg===="), (.base32HexPadUpper, "TVFVG====", mb"TVFVG====")
  , (.base58Btc, "zLBG", mb"zLBG")
  , (.base64, "m+/8", mb"m+/8"), (.base64Pad, "M+/8=", mb"M+/8=")
  , (.base64Url, "u-_8", mb"u-_8"), (.base64UrlPad, "U-_8=", mb"U-_8=")
  ]

open Silmaril.Multibase in
example : (prefixed.all fun (profile, text, bytes) => decide
    (bytes = [0xfb, 0xff] ∧ (decode text).toOption = some (profile, bytes) ∧
      encode profile bytes = text)) = true := by decide +kernel

example : Silmaril.Base64.Profile.urlUnpadded.decode? "-_8" =
    some (b64url"-_8" : List UInt8) := by decide +kernel

/-- error: malformed base16 payload, expected pairs of lowercase hex digits -/
#guard_msgs in
example : List UInt8 := b16"f"

/-- error: malformed base58btc payload, expected raw Bitcoin Base58 digits -/
#guard_msgs in
example : List UInt8 := b58"10"

/-- error: malformed base64url payload, expected the canonical alphabet, length and padding -/
#guard_msgs in
example : List UInt8 := b64url"+/8"

/-- error: malformed base64pad payload, expected the canonical alphabet, length and padding -/
#guard_msgs in
example : List UInt8 := mb"M+/8=\n"

/-- error: noncanonical base16 payload, use "fbff" -/
#guard_msgs in
example : List UInt8 := b16"FBff"

/-- error: noncanonical base32padupper payload, use "7P7Q====" -/
#guard_msgs in
example : List UInt8 := b32"7p7q"

/-- error: noncanonical base64pad payload, use "+/8=" -/
#guard_msgs in
example : List UInt8 := b64"+/8"

/-- error: noncanonical base64urlpad payload, use "U-_8=" -/
#guard_msgs in
example : List UInt8 := mb"U-_9="

/-- error: noncanonical base32hexpadupper payload, use "TVFVG====" -/
#guard_msgs in
example : List UInt8 := mb"TVFVH===="

/-- error: missing multibase prefix in empty literal -/
#guard_msgs in
example : List UInt8 := mb""

/-- error: unknown multibase prefix '🦀' -/
#guard_msgs in
example : List UInt8 := mb"🦀00"

/-- error: unsupported multibase prefix '🚀' (base256emoji) -/
#guard_msgs in
example : List UInt8 := mb"🚀00"

/-- error: unsupported multibase prefix 'Q' (reserved) -/
#guard_msgs in
example : List UInt8 := mb"Q00"

end Literals

open Lean Elab Command in
local elab "#check_encoded_scope_closed" : command => do
  for input in ["b16\"00\"", "mb\"f00\""] do
    if let .ok _ := Parser.runParserCategory (← getEnv) `term input then
      throwError "expected {input} to require `open scoped Silmaril.EncodedBytes`"

#check_encoded_scope_closed

example (b16 : String → Nat) : b16 "00" = b16 ("00" : String) := rfl
example : "f00".length = 3 := rfl

section EncodedScopeAlone
open scoped Silmaril.EncodedBytes

example : (b16"00fbff" : List UInt8) = [0x00, 0xfb, 0xff] := rfl
example : r"\x30" = "\\x30" := rfl
example : s!"a{"b"}" = "ab" := rfl

end EncodedScopeAlone

namespace TaggedString

scoped macro (name := taggedString) ident noWs str : term => `("tagged")

end TaggedString

section CoexistingScopes

open scoped TaggedString

private def tag (value : String) : String := value

example : tag"input" = "tagged" := rfl

open scoped Silmaril.ByteLiteral Silmaril.EncodedBytes

example : (tag"input", (b"\xFF" : List UInt8), (b16"ff" : List UInt8)) =
    ("tagged", [0xFF], [0xFF]) := rfl
example : tag "input" = "input" := rfl
example : b16tag"input" = "tagged" := rfl

end CoexistingScopes

end EncodedByteCookbook
