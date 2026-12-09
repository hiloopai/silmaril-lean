module

import Silmaril.Formats.Multibase.Thms

namespace Silmaril.Multibase

-- The same two bytes exercise hex letters, both Base32 alphabets, and the distinctive
-- standard and URL Base64 digits. This table uses independently calculated spellings.
private def spellings : List (Profile × String) :=
  [ (.base16, "ffbff"), (.base16Upper, "FFBFF")
  , (.base32, "b7p7q"), (.base32Upper, "B7P7Q")
  , (.base32Pad, "c7p7q===="), (.base32PadUpper, "C7P7Q====")
  , (.base32Hex, "vvfvg"), (.base32HexUpper, "VVFVG")
  , (.base32HexPad, "tvfvg===="), (.base32HexPadUpper, "TVFVG====")
  , (.base58Btc, "zLBG")
  , (.base64, "m+/8"), (.base64Pad, "M+/8=")
  , (.base64Url, "u-_8"), (.base64UrlPad, "U-_8=")
  ]

example : (spellings.all fun (profile, text) => decide (
    encode profile [0xfb, 0xff] = text ∧
      (decode text).toOption = some (profile, [0xfb, 0xff]) ∧
      (decode (String.singleton profile.code)).toOption = some (profile, []))) = true := by
  decide +kernel

example : (decode "z11LBG").toOption = some (.base58Btc, [0, 0, 0xfb, 0xff]) := by
  decide +kernel

example : decode "" = .error .missingPrefix := rfl
example : decode "?zz" = .error (.unknownPrefix '?') := rfl
example : decode "🦀zz" = .error (.unknownPrefix '🦀') := rfl
example : decode "🚀zz" = .error (.unsupportedPrefix '🚀') := rfl
example : decode "Z0" = .error (.unsupportedPrefix 'Z') := rfl
example : decode (String.ofList ['\x00', 'z']) = .error (.unsupportedPrefix '\x00') := rfl
example : decode "0" = .error (.unsupportedPrefix '0') := rfl
example : lookup '🚀' = some (.unsupported '🚀' (some "base256emoji") .experimental) := by
  decide +kernel

example : decode "fFBff" = .error (.malformedPayload .base16) := rfl
example : decode "F0" = .error (.malformedPayload .base16Upper) := rfl
example : decode "b7P7Q" = .error (.malformedPayload .base32) := rfl
example : decode "B7P7Q====" = .error (.malformedPayload .base32Upper) := rfl
example : decode "c7p7q" = .error (.malformedPayload .base32Pad) := rfl
example : decode "TVFVH====" = .error (.malformedPayload .base32HexPadUpper) := rfl
example : (match decode "z0" with
    | .error (.malformedPayload .base58Btc) => true
    | _ => false) = true := by decide +kernel
example : decode "u+/8" = .error (.malformedPayload .base64Url) := rfl
example : decode "U-_9=" = .error (.malformedPayload .base64UrlPad) := rfl
example : decode "M+/8=\n" = .error (.malformedPayload .base64Pad) := rfl
example : decode "m🚀" = .error (.malformedPayload .base64) := rfl

end Silmaril.Multibase
