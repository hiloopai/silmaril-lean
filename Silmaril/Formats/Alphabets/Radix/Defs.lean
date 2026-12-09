module

public import Silmaril.Formats.Alphabets.Core.Thms
public import Silmaril.Encoding.Base16
public import Silmaril.Encoding.Base32
public import Silmaril.Encoding.Base64
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

/-!
# Radix digit alphabets

Digit tables for base32, base45, base58, base64 and base85, as ordered alphabets. The
position of a digit is its value. Padding is never a digit. `'='` is outside every table
that a padded profile uses. Z85 uses `'='` as a digit and has no padding.

| alphabet | digits | source |
|----------|--------|--------|
| `base32Rfc4648` | `A–Z 2–7` | RFC 4648 §6, Table 3 |
| `base32Hex` | `0–9 A–V` | RFC 4648 §7, Table 4 |
| `base32Crockford` | `0–9 A–Z` without `I L O U` | Crockford, *Base 32* |
| `zBase32` | `ybndrfg8ejkmcpqxot1uwisza345h769` | O'Whielacronx, *human-oriented base-32* |
| `bech32` | `qpzry9x8gf2tvdw0s3jn54khce6mua7l` | BIP 173, "Bech32" |
| `geohash` | `0–9 b–z` without `a i l o` | Niemeyer's geohash.org encoding |
| `base45` | `0–9 A–Z`, space, `$%*+-./:` | RFC 9285 §4 |
| `base58Bitcoin` | `1–9 A–Z a–z` without `0 I O l` | `Silmaril.Base58.Internal.alphabet` |
| `base58Flickr` | `1–9 a–z A–Z` without `0 I O l` | Flickr short URLs |
| `base58Ripple` | `rpshnaf39wBUDNEGHJKLM4PQRST7VWXYZ2bcdeCg65jkm8oFqi1tuvAxyz` | XRP Ledger |
| `base64Std` | `A–Z a–z 0–9 + /` | RFC 4648 §4 |
| `base64Url` | `A–Z a–z 0–9 - _` | RFC 4648 §5 |
| `base64Imap` | `A–Z a–z 0–9 + ,` | RFC 3501 §5.1.3 (modified UTF-7) |
| `base64Bcrypt` | `. / A–Z a–z 0–9` | OpenBSD `bcrypt.c` |
| `base64Crypt` | `. / 0–9 A–Z a–z` | glibc `crypt` (SHA-crypt `b64_from_24bit`) |
| `ascii85` | `!`–`u` | Adobe PostScript Language Reference, 3rd ed., `ASCII85Encode` |
| `base85Rfc1924` | `0–9 A–Z a–z !#$%&()*+-;<=>?@^_`` `{|}~` | RFC 1924 §4 |
| `z85` | `0–9 a–z A–Z .-:+=^!/*?&<>()[]{}@%$#` | ZeroMQ RFC 32/Z85 |

A table fixes only the digits. Bit order, grouping, checksums and case rules belong to
the codec. `base64Crypt` uses the crypt digits with little-endian 24-bit groups, so it
is not offered as a `Base64.Alphabet` for the RFC 4648 big-endian codec. Crockford
decoding is case-insensitive and reads `I`, `L` as `1` and `O` as `0`
(`crockfordValue?`). This decoder is not injective. Bech32 encoders emit lowercase only,
while decoders accept either case but not mixed case. Geohash and Z85 have no padding.

`Ordered.toRadix` turns a table of `2 ^ bits` pad-free digits into a
`Silmaril.Radix.Alphabet bits`. The existing RFC 4648 base32 and base16 codecs
(`Silmaril.Base32`, `Silmaril.Base16`) then run on any catalog table of that size.
`Ordered.toBase64` does the same for `Silmaril.Base64.Alphabet`.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets

/-! ## Adapters to the RFC 4648 codecs -/

namespace Ordered

variable (A : Ordered)

/-- A table of `2 ^ bits` digits without `'='` as a radix alphabet of the RFC 4648
codecs. -/
def toRadix (bits : Nat) (hsize : A.size = 2 ^ bits) (hpad : A.mem '=' = false) :
    Radix.Alphabet bits where
  digit i := A.get (i.cast hsize.symm)
  value? c := (A.index? c).map (Fin.cast hsize)
  value?_digit _ := (A.map_index?_eq_some_iff hsize).mpr rfl
  digit_of_value? h := (A.map_index?_eq_some_iff hsize).mp h
  value?_pad := by simp [A.index?_eq_none_of_mem hpad]

/-- A table of 64 digits without `'='` as a base64 alphabet of the RFC 4648 codec. -/
def toBase64 (hsize : A.size = 64) (hpad : A.mem '=' = false) : Base64.Alphabet where
  digit i := A.get (i.cast hsize.symm)
  value? c := (A.index? c).map (Fin.cast hsize)
  value?_digit _ := (A.map_index?_eq_some_iff hsize).mpr rfl
  digit_of_value? h := (A.map_index?_eq_some_iff hsize).mp h
  value?_pad := by simp [A.index?_eq_none_of_mem hpad]
  digit_injective _ _ h := Fin.ext (by simpa using congrArg Fin.val (A.get_injective h))

end Ordered

/-- The digit table of a radix alphabet, in value order. -/
def _root_.Silmaril.Radix.Alphabet.toOrdered {bits : Nat} (R : Radix.Alphabet bits) : Ordered :=
  ⟨(List.finRange (2 ^ bits)).map R.digit,
    List.Nodup.map R.digit_injective (List.nodup_finRange _)⟩

/-- The digit table of a base64 alphabet, in value order. -/
def _root_.Silmaril.Base64.Alphabet.toOrdered (R : Base64.Alphabet) : Ordered :=
  ⟨(List.finRange 64).map R.digit, List.Nodup.map R.digit_injective (List.nodup_finRange _)⟩

namespace Radix

/-! ## Base32 -/

/-- RFC 4648 §6, Table 3. -/
def base32Rfc4648 : Ordered := Ordered.ofString "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"

/-- RFC 4648 §7, Table 4 ("base32hex"). -/
def base32Hex : Ordered := Ordered.ofString "0123456789ABCDEFGHIJKLMNOPQRSTUV"

/-- Douglas Crockford's base32 encode symbols: `0–9 A–Z` without `I L O U`. -/
def base32Crockford : Ordered := Ordered.ofString "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

/-- z-base-32 (Zooko O'Whielacronx, 2002). -/
def zBase32 : Ordered := Ordered.ofString "ybndrfg8ejkmcpqxot1uwisza345h769"

/-- The Bech32 data characters (BIP 173). -/
def bech32 : Ordered := Ordered.ofString "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

/-- The geohash base32 digits: `0–9 b–z` without `a i l o`. -/
def geohash : Ordered := Ordered.ofString "0123456789bcdefghjkmnpqrstuvwxyz"

/-- Crockford decoding: either case, with `I`, `L` read as `1` and `O` read as `0`.
Hyphens, which Crockford allows for readability, and the check symbols `* ~ $ = U` are
outside this digit decoder. -/
def crockfordValue? (c : Char) : Option Nat :=
  let u := c.toUpper
  let u := if u = 'I' || u = 'L' then '1' else if u = 'O' then '0' else u
  (base32Crockford.index? u).map Fin.val

/-! ## Base45 -/

/-- RFC 9285 §4, Table 1: `0–9 A–Z`, space and `$ % * + - . / :`. -/
def base45 : Ordered := Ordered.ofString "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:"

/-! ## Base58 -/

/-- The Bitcoin base58 alphabet. -/
def base58Bitcoin : Ordered :=
  Ordered.ofString "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

/-- The Flickr base58 alphabet: the Bitcoin digits with the cases swapped in order. -/
def base58Flickr : Ordered :=
  Ordered.ofString "123456789abcdefghijkmnopqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ"

/-- The XRP Ledger (Ripple) base58 alphabet. -/
def base58Ripple : Ordered :=
  Ordered.ofString "rpshnaf39wBUDNEGHJKLM4PQRST7VWXYZ2bcdeCg65jkm8oFqi1tuvAxyz"

/-! ## Base64 -/

/-- RFC 4648 §4, Table 1. -/
def base64Std : Ordered :=
  Ordered.ofString "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- RFC 4648 §5, Table 2. -/
def base64Url : Ordered :=
  Ordered.ofString "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

/-- The modified base64 of IMAP mailbox names (RFC 3501 §5.1.3): `,` replaces `/`. -/
def base64Imap : Ordered :=
  Ordered.ofString "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+,"

/-- The bcrypt digits (OpenBSD `bcrypt.c`, `Base64Code`). -/
def base64Bcrypt : Ordered :=
  Ordered.ofString "./ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"

/-- The traditional crypt digits (`./0-9A-Za-z`, glibc `b64t`). -/
def base64Crypt : Ordered :=
  Ordered.ofString "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"

/-! ## Base85 -/

/-- Adobe Ascii85: the 85 consecutive characters `!` (`U+0021`) to `u` (`U+0075`). The
`z` abbreviation and the `<~ ~>` delimiters are outside the digits. -/
def ascii85 : Ordered := Ordered.codeRange 0x21 85

/-- RFC 1924 §4 (an April 1 RFC, used by Git binary patches). -/
def base85Rfc1924 : Ordered :=
  Ordered.ofString
    "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"

/-- ZeroMQ Z85 (RFC 32/Z85). It contains `=`. -/
def z85 : Ordered :=
  Ordered.ofString
    "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ.-:+=^!/*?&<>()[]{}@%$#"

/-! ## Codec objects -/

/-- Crockford's table for the RFC 4648 base32 codec (unpadded use). -/
def crockfordRadix : Silmaril.Radix.Alphabet 5 := base32Crockford.toRadix 5 rfl rfl

/-- z-base-32 for the RFC 4648 base32 codec (unpadded use). -/
def zBase32Radix : Silmaril.Radix.Alphabet 5 := zBase32.toRadix 5 rfl rfl

/-- The Bech32 table for the base32 codec. Bech32 itself packs 8-bit data into 5-bit
groups the same way, but adds a human-readable part and a checksum. -/
def bech32Radix : Silmaril.Radix.Alphabet 5 := bech32.toRadix 5 rfl rfl

/-- The IMAP table for the base64 codec. RFC 3501 uses it unpadded. -/
def imapBase64 : Base64.Alphabet := base64Imap.toBase64 rfl rfl

/-- The bcrypt table for the base64 codec. bcrypt uses it unpadded. -/
def bcryptBase64 : Base64.Alphabet := base64Bcrypt.toBase64 rfl rfl

end Radix

end Silmaril.Formats.Alphabets
