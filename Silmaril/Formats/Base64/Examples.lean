module

import Silmaril.Formats.Base64.Thms

namespace Silmaril.Base64

-- RFC 4648 §10 and alphabet-sensitive §4 and §5 examples.
example : Profile.standardPadded.decode? "" = some [] := by decide +kernel
example : Profile.standardPadded.decode? "Zm9vYmE=" = some [102, 111, 111, 98, 97] :=
  by decide +kernel
example : Profile.standardUnpadded.encode [0xff, 0xef] = "/+8" := by decide +kernel
example : Profile.urlPadded.encode [0xff, 0xef] = "_-8=" := by decide +kernel
example : Profile.urlUnpadded.decode? "_-8" = some [0xff, 0xef] := by decide +kernel

-- Bad length, missing or excessive padding, and padding before the final group.
example : Profile.standardPadded.decode? "Z" = none := by decide +kernel
example : Profile.standardPadded.decode? "Zg=" = none := by decide +kernel
example : Profile.standardPadded.decode? "Zg===" = none := by decide +kernel
example : Profile.standardPadded.decode? "Zg==Zm8=" = none := by decide +kernel
example : Profile.urlUnpadded.decode? "_-8=" = none := by decide +kernel

-- Foreign alphabet characters, whitespace and non-ASCII input.
example : Profile.standardPadded.decode? "_-8=" = none := by decide +kernel
example : Profile.urlPadded.decode? "/+8=" = none := by decide +kernel
example : Profile.standardPadded.decode? "Zg==\n" = none := by decide +kernel
example : Profile.standardPadded.decode? "éw==" = none := by decide +kernel

-- Nonzero unused bits in one-byte and two-byte tails.
example : Profile.standardPadded.decode? "Zh==" = none := by decide +kernel
example : Profile.standardPadded.decode? "Zm9=" = none := by decide +kernel
example : Profile.standardUnpadded.decode? "Zh" = none := by decide +kernel
example : Profile.urlUnpadded.decode? "_-9" = none := by decide +kernel

-- Compatibility permits exactly the padding difference.
example : decodeOptionalPadding? .std "Zm9v" = some [102, 111, 111] := by decide +kernel
example : decodeOptionalPadding? .std "Zg" = some [102] := by decide +kernel
example : decodeOptionalPadding? .std "Zg==" = some [102] := by decide +kernel
example : decodeOptionalPadding? .url "_-8" = some [0xff, 0xef] := by decide +kernel
example : decodeOptionalPadding? .url "_-8=" = some [0xff, 0xef] := by decide +kernel
example : decodeOptionalPadding? .std "Zg=" = none := by decide +kernel
example : decodeOptionalPadding? .std "Zg===" = none := by decide +kernel
example : decodeOptionalPadding? .std "Z g=" = none := by decide +kernel
example : decodeOptionalPadding? .url "/-8" = none := by decide +kernel
example : decodeOptionalPadding? .url "_-9=" = none := by decide +kernel

end Silmaril.Base64
