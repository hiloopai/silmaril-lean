# Encoded byte literals

Import `Silmaril.Formats.Multibase.Syntax` and open
`Silmaril.EncodedBytes` as a scope. Write the prefix immediately before the
opening quote. The decoded value defaults to `ByteArray`. An expected type
can select `List UInt8`, `Silmaril.KBytes`, its well-formed subtype, or another
carrier with a sound `Silmaril.ByteLiteral.OfBytes` instance.

```lean
import Silmaril.Formats.Multibase.Syntax

open scoped Silmaril.EncodedBytes Silmaril.ByteLiteral

example : (b16"00fbff" : ByteArray).data.toList = [0x00, 0xfb, 0xff] := rfl
example : (b32"AD576===" : List UInt8) = b"\x00\xFB\xFF" := rfl
example : (b58"1LBG" : Silmaril.KBytes) = Silmaril.KBytes.leaf 3 0xfffb00 := rfl
example : (b64"APv/" : {t : Silmaril.KBytes // t.wf = true}).1 =
    Silmaril.KBytes.leaf 3 0xfffb00 := rfl
example : mb"uAPv_".size = 3 := rfl
```

The scope opening can be local to a section. A bare string remains a
`String`, and a spaced application such as `b16 "00"` uses the ordinary Lean
identifier `b16`. Open `Silmaril.ByteLiteral` separately to use the
[raw byte literal](byte-literals.md) syntax alongside these encodings. Each parser
matches its own exact prefixes, so unrelated scoped literals such as `tag"input"`
retain their meaning.

## Profile choices

| Literal | Canonical payload | Multibase prefix for the same profile |
| --- | --- | --- |
| `b16"fbff"` | Lowercase Base16 | `f` |
| `b16upper"FBFF"` | Uppercase Base16, RFC 4648 §8 | `F` |
| `b32"7P7Q===="` | Uppercase RFC 4648 §6 Base32, padded | `C` |
| `b32nopad"7P7Q"` | Uppercase RFC 4648 §6 Base32, unpadded | `B` |
| `b32hex"VFVG===="` | Uppercase RFC 4648 §7 Base32hex, padded | `T` |
| `b32hexnopad"VFVG"` | Uppercase RFC 4648 §7 Base32hex, unpadded | `V` |
| `b58"LBG"` | Raw Bitcoin Base58, one `1` per leading zero byte | `z` |
| `b64"+/8="` | RFC 4648 §4 standard Base64, padded | `M` |
| `b64nopad"+/8"` | RFC 4648 §4 standard Base64, unpadded | `m` |
| `b64url"-_8"` | RFC 4648 §5 URL-safe Base64, unpadded | `u` |
| `b64urlpad"-_8="` | RFC 4648 §5 URL-safe Base64, padded | `U` |

Each row encodes `[0xfb, 0xff]`. `mb"…"` takes any of the
[15 supported multibase prefixes](projects/formats/multibase.md#coverage), including
the lowercase Base32 and Base32hex variants. The first Unicode scalar selects
the profile. An empty base-specific payload or a supported multibase prefix alone
encodes zero bytes. [RFC 4648 §§3–8](https://www.rfc-editor.org/rfc/rfc4648#section-3)

## Elaboration and errors

The quoted token has normal Lean string semantics. For example,
`b16"\x30\x30"` passes the string `"00"` to the decoder. Elaboration passes
the entire string value verbatim to `Multibase.Profile.decodePayload?` for
base-specific literals and to `Multibase.decode` for `mb`. Success
emits a checked term through the same typed constructor as raw byte literals.

| Input | Elaboration error |
| --- | --- |
| `b16"f"` | Malformed Base16 payload. The decoder requires pairs of hex digits. |
| `b32"7p7q"` | Noncanonical Base32 payload. The message suggests `"7P7Q===="`. |
| `mb"U-_9="` | Noncanonical Base64url payload with nonzero unused bits. The message suggests `"U-_8="`. |
| `mb"🚀00"` | Unsupported multibase prefix `🚀`, known as `base256emoji`. |
| `mb"🦀00"` | Unknown multibase prefix `🦀`. |
| `mb""` | Missing multibase prefix. |

Whitespace in the string value, foreign alphabet characters, and invalid
length or padding are rejected. After a strict decode fails, the diagnostic
may suggest a canonical spelling for alternate case, omitted or fully supplied
padding in the wrong profile, or nonzero unused bits. Each suggestion is based on a
strictly decoded candidate and the chosen profile's encoder. Every such input
still fails elaboration.

For text supplied as a runtime value, import
`Silmaril.Formats.Multibase.Defs` to call the same pure API.

```lean
import Silmaril.Formats.Multibase.Syntax
import Silmaril.Formats.Multibase.Defs

open scoped Silmaril.EncodedBytes

example : Silmaril.Base64.Profile.urlUnpadded.decode? "-_8" =
    some (b64url"-_8" : List UInt8) := by decide +kernel
```

The [checked cookbook](../Silmaril/Formats/Multibase/LiteralExamples.lean)
also exercises all profiles, diagnostics and the scope boundary.

```sh
lake build --wfail +Silmaril.Formats.Multibase.LiteralExamples
```

## Source pins

The frontend uses the typed construction from
[#6893 at `1920b2fd673e9de558e9de1825fe36559e4e7ec9`](https://github.com/hiloopai/silmaril-lean/commit/1920b2fd673e9de558e9de1825fe36559e4e7ec9)
and the pure profile API from
[#6910 at `d5a13c6b2b600097786d7ceb247d1051c8da46ad`](https://github.com/hiloopai/silmaril-lean/commit/d5a13c6b2b600097786d7ceb247d1051c8da46ad).
The [multibase source pins](projects/formats/multibase.md#source-pins) record the exact
registry revision and hashes used by that API. The
[Bitcoin Base58 source pin](projects/formats/base58.md) records the alphabet reference.
