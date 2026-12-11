module

import Silmaril.Formats.Base58.Thms

namespace Silmaril.Base58

-- Both directions of selected Bitcoin Core v28.0 vectors. See docs/projects/formats/base58.md.
private def referenceVectors : List (List UInt8 × String) :=
  [([], ""), ([0x61], "2g"), ([0x62, 0x62, 0x62], "a3gV"),
    ("simply a long string".toUTF8.data.toList, "2cFupjhnEsSn59qHXstmK2ffpLv2"),
    ([0x00, 0xeb, 0x15, 0x23, 0x1d, 0xfc, 0xeb, 0x60, 0x92, 0x58, 0x86, 0xb6,
      0x7d, 0x06, 0x52, 0x99, 0x92, 0x59, 0x15, 0xae, 0xb1, 0x72, 0xc0, 0x66, 0x47],
      "1NS17iag9jJgTHD1VXjvLCEnZuQ3rJDE9L"),
    (List.replicate 10 0, "1111111111"),
    ([0x00, 0x01, 0x11, 0xd3, 0x8e, 0x5f, 0xc9, 0x07, 0x1f, 0xfc, 0xd2, 0x0b,
      0x4a, 0x76, 0x3c, 0xc9, 0xae, 0x4f, 0x25, 0x2b, 0xb4, 0xe4, 0x8f, 0xd6,
      0x6a, 0x83, 0x5e, 0x25, 0x2a, 0xda, 0x93, 0xff, 0x48, 0x0d, 0x6d, 0xd4,
      0x3d, 0xc6, 0x2a, 0x64, 0x11, 0x55, 0xa5],
      "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz")]

example : referenceVectors.all (fun (bytes, text) => encode bytes == text) = true :=
  by decide +kernel
example : referenceVectors.all (fun (bytes, text) => decode? text == some bytes) = true :=
  by decide +kernel

-- Zero bytes at the front, in the magnitude, and at the end of the byte stream.
example : encode [0, 0, 1] = "112" := by decide +kernel
example : decode? "112" = some [0, 0, 1] := by decide +kernel
example : encode [0, 1, 0, 0] = "1LUw" := by decide +kernel
example : decode? "1LUw" = some [0, 1, 0, 0] := by decide +kernel
example : decode? "1" = some [0] := by decide +kernel
example : decode? "21" = some [58] := by decide +kernel

-- Ambiguous glyphs, whitespace in each position, padding, NUL and Unicode.
example : ["0", "I", "O", "l", "2g0", " 2g", "2 g", "2g\t", "2g\r\n", " ",
    "2g=", "2g\x00", "é2g"].all (fun text => (decode? text).isNone) = true :=
  by decide +kernel

end Silmaril.Base58
