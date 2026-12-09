module

import Silmaril.Formats.Base32.Thms

/-! The padded vectors are from [RFC 4648 §10](https://www.rfc-editor.org/rfc/rfc4648.html#section-10).
`Silmaril.Encoding.Base32` checks all §10 encodings. These examples exercise the named profiles
and compatibility decoder.
-/

namespace Silmaril.Base32

private def foobar : List UInt8 := [0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72]

example : Profile.standardPadded.encode foobar = "MZXW6YTBOI======" ∧
    Profile.standardPadded.decode? "MZXW6YTBOI======" = some foobar ∧
    Profile.standardUnpadded.encode foobar = "MZXW6YTBOI" ∧
    Profile.standardUnpadded.decode? "MZXW6YTBOI" = some foobar := by decide +kernel

example : Profile.hexPadded.encode foobar = "CPNMUOJ1E8======" ∧
    Profile.hexPadded.decode? "CPNMUOJ1E8======" = some foobar ∧
    Profile.hexUnpadded.encode foobar = "CPNMUOJ1E8" ∧
    Profile.hexUnpadded.decode? "CPNMUOJ1E8" = some foobar := by decide +kernel

example : Profile.standardPadded.decode? "MY" = none ∧
    Profile.standardUnpadded.decode? "MY======" = none ∧
    Profile.hexPadded.decode? "CO" = none ∧
    Profile.hexUnpadded.decode? "CO======" = none := by decide +kernel

-- Compatibility accepts both spellings of a partial group and the shared spelling of a full group.
example : decodeOptionalPadding? .std "MY======" = some [0x66] ∧
    decodeOptionalPadding? .std "MY" = some [0x66] ∧
    decodeOptionalPadding? .std "MZXW6YTB" = some [0x66, 0x6f, 0x6f, 0x62, 0x61] := by
  decide +kernel

example : decodeOptionalPadding? .hex "CO======" = some [0x66] ∧
    decodeOptionalPadding? .hex "CO" = some [0x66] ∧
    decodeOptionalPadding? .hex "CPNMUOJ1" = some [0x66, 0x6f, 0x6f, 0x62, 0x61] := by
  decide +kernel

-- Lowercase, whitespace, wrong alphabet, nonzero spare bits, and an impossible digit count.
example : ["my======", "M Y=====", "MY\n", "0Y======", "MZ======", "MZ", "MZX"].all
    (fun text => (decodeOptionalPadding? .std text).isNone) = true := by decide +kernel

example : ["co======", "C O=====", "CO\n", "WO======", "CP======", "CP", "CPN"].all
    (fun text => (decodeOptionalPadding? .hex text).isNone) = true := by decide +kernel

-- Partial, excessive, and internal padding, including padding before a subsequent group.
example : ["MY=====", "MY=======", "M=Y=====", "MY======MZXW6YTB"].all
    (fun text => (decodeOptionalPadding? .std text).isNone) = true := by decide +kernel

example : ["CO=====", "CO=======", "C=O=====", "CO======CPNMUOJ1"].all
    (fun text => (decodeOptionalPadding? .hex text).isNone) = true := by decide +kernel

end Silmaril.Base32
