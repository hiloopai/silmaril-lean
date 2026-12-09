module

public import Silmaril.Formats.Alphabets.Radix.Defs
public import Silmaril.Formats.Alphabets.Latin.Thms
public import Silmaril.Formats.Base58.Defs
public import Silmaril.Formats.Multibase.Defs

/-!
# Laws of the radix digit tables

* **Reuse.** The catalog tables are the digit tables already used by the codecs:
  `Base32.Alphabet.std` and `.hex`, `Base16.Alphabet.upper` and `.lower`,
  `Base64.Alphabet.std` and `.url`, the Bitcoin `Base58.Internal.alphabet`, and the
  lowercase multibase base32 table.
* **Well-formedness.** Every table has the expected size. Each table used with padding
  omits `'='`. Z85 contains `'='`.
* **Differences.** Each table excludes specific characters. The three base58 tables are
  orderings of one set. RFC 4648 base64 variants differ only at values 62 and 63.
  Crockford decoding is not injective.
* **Renamings.** Prefix tables give `Fin.castLE` renamings, for example `hexUpper ⟶
  base32Hex ⟶ alnumUpper ⟶ base45`.
* **Codec use.** RFC 4648 §10 vectors run through tables built by `toRadix` and
  `toBase64`.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Radix

open CategoryTheory Silmaril.Formats.TextDecoder Silmaril.Formats.Alphabets.Latin

/-! ## Sizes and padding -/

theorem sizes : base32Rfc4648.size = 32 ∧ base32Hex.size = 32 ∧ base32Crockford.size = 32 ∧
    zBase32.size = 32 ∧ bech32.size = 32 ∧ geohash.size = 32 ∧ base45.size = 45 ∧
    base58Bitcoin.size = 58 ∧ base58Flickr.size = 58 ∧ base58Ripple.size = 58 ∧
    base64Std.size = 64 ∧ base64Url.size = 64 ∧ base64Imap.size = 64 ∧
    base64Bcrypt.size = 64 ∧ base64Crypt.size = 64 ∧ ascii85.size = 85 ∧
    base85Rfc1924.size = 85 ∧ z85.size = 85 := by decide +kernel

/-- No padded profile uses `'='` as a digit. -/
theorem pad_not_digit : base32Rfc4648.mem '=' = false ∧ base32Hex.mem '=' = false ∧
    base64Std.mem '=' = false ∧ base64Url.mem '=' = false ∧ base45.mem '=' = false ∧
    base58Bitcoin.mem '=' = false := by decide +kernel

/-- Z85 uses `'='` as a digit, so it has no `'='` padding and no `toRadix` object. -/
theorem z85_mem_eq : z85.mem '=' = true := by decide +kernel

/-! ## Agreement with the codecs' own tables -/

theorem base32Rfc4648_digit (i : Fin 32) :
    (base32Rfc4648.toRadix 5 rfl rfl).digit i = Base32.Alphabet.std.digit i := by
  revert i; decide +kernel

theorem base32Hex_digit (i : Fin 32) :
    (base32Hex.toRadix 5 rfl rfl).digit i = Base32.Alphabet.hex.digit i := by
  revert i; decide +kernel

theorem hexUpper_digit (i : Fin 16) :
    (hexUpper.toRadix 4 rfl rfl).digit i = Base16.Alphabet.upper.digit i := by
  revert i; decide +kernel

theorem hexLower_digit (i : Fin 16) :
    (hexLower.toRadix 4 rfl rfl).digit i = Base16.Alphabet.lower.digit i := by
  revert i; decide +kernel

theorem base64Std_digit (i : Fin 64) :
    (base64Std.toBase64 rfl rfl).digit i = Base64.Alphabet.std.digit i := by
  revert i; decide +kernel

theorem base64Url_digit (i : Fin 64) :
    (base64Url.toBase64 rfl rfl).digit i = Base64.Alphabet.url.digit i := by
  revert i; decide +kernel

theorem base32Rfc4648_toOrdered :
    Base32.Alphabet.std.toOrdered.symbols = base32Rfc4648.symbols := by
  decide +kernel

theorem base64Std_toOrdered : Base64.Alphabet.std.toOrdered.symbols = base64Std.symbols := by
  decide +kernel

theorem base58Bitcoin_internal : base58Bitcoin.symbols = Base58.Internal.alphabet.toList := by
  decide +kernel

/-- Multibase `b` (lowercase base32) is the RFC 4648 table mapped to lowercase. -/
theorem multibase_base32Lower :
    (Silmaril.Radix.Alphabet.toOrdered Multibase.Profile.Internal.base32Lower).symbols =
      base32Rfc4648.symbols.map Char.toLower := by
  decide +kernel

/-! ## Differences -/

theorem base32Crockford_excludes : base32Crockford.symbols = alnumUpper.symbols.filter
    (fun c => c ∉ ['I', 'L', 'O', 'U']) := by decide +kernel

theorem base58Bitcoin_excludes : base58Bitcoin.symbols = alnum.symbols.filter
    (fun c => c ∉ ['0', 'I', 'O', 'l']) := by decide +kernel

theorem bech32_excludes :
    ∀ c ∈ alnumLower.symbols, c ∉ bech32.symbols ↔ c ∈ ['1', 'b', 'i', 'o'] := by
  decide +kernel

theorem geohash_excludes : geohash.symbols = alnumLower.symbols.filter
    (fun c => c ∉ ['a', 'i', 'l', 'o']) := by decide +kernel

/-- The base58 tables hold the same 58 characters in three orders. -/
theorem base58_same_set : base58Bitcoin.Sub base58Flickr ∧ base58Flickr.Sub base58Bitcoin ∧
    base58Bitcoin.Sub base58Ripple ∧ base58Ripple.Sub base58Bitcoin ∧
    base58Bitcoin.symbols ≠ base58Flickr.symbols ∧
    base58Bitcoin.symbols ≠ base58Ripple.symbols := by
  decide +kernel

/-- RFC 4648 §4 and §5 agree below 62 and differ at 62 and 63. -/
theorem base64Std_url_agree (i : Fin 64) (h : i.val < 62) :
    base64Std.get (i.cast rfl) = base64Url.get (i.cast rfl) := by
  revert i; decide +kernel

theorem base64Std_url_differ :
    base64Std.get ⟨62, by decide⟩ = '+' ∧ base64Url.get ⟨62, by decide⟩ = '-' ∧
    base64Std.get ⟨63, by decide⟩ = '/' ∧ base64Url.get ⟨63, by decide⟩ = '_' ∧
    base64Imap.get ⟨63, by decide⟩ = ',' := by decide +kernel

/-- The bcrypt and crypt tables hold the same characters in different orders. -/
theorem bcrypt_crypt : base64Bcrypt.Sub base64Crypt ∧ base64Crypt.Sub base64Bcrypt ∧
    base64Bcrypt.symbols ≠ base64Crypt.symbols := by decide +kernel

/-- Crockford decoding reads several characters as one value. -/
theorem crockfordValue?_aliases :
    crockfordValue? 'O' = some 0 ∧ crockfordValue? 'o' = some 0 ∧ crockfordValue? '0' = some 0 ∧
    crockfordValue? 'I' = some 1 ∧ crockfordValue? 'l' = some 1 ∧ crockfordValue? '1' = some 1 ∧
    crockfordValue? 'z' = some 31 ∧ crockfordValue? 'U' = none := by decide +kernel

theorem crockfordValue?_not_injOnDom : ¬ InjOnDom crockfordValue? := fun h =>
  absurd (h (s := 'O') (s' := '0') (a := 0) (by decide +kernel) (by decide +kernel)) (by decide)

/-! ## Renamings between tables -/

def hexUpperToBase32Hex : hexUpper.toCharDecoder ⟶ base32Hex.toCharDecoder :=
  hexUpper.prefixHom base32Hex (by decide +kernel)

def base32HexToAlnumUpper : base32Hex.toCharDecoder ⟶ alnumUpper.toCharDecoder :=
  base32Hex.prefixHom alnumUpper (by decide +kernel)

def alnumUpperToBase45 : alnumUpper.toCharDecoder ⟶ base45.toCharDecoder :=
  alnumUpper.prefixHom base45 (by decide +kernel)

def upperToBase32 : upper.toCharDecoder ⟶ base32Rfc4648.toCharDecoder :=
  upper.prefixHom base32Rfc4648 (by decide +kernel)

def casedToBase64 : cased.toCharDecoder ⟶ base64Std.toCharDecoder :=
  cased.prefixHom base64Std (by decide +kernel)

def alnumToRfc1924 : alnum.toCharDecoder ⟶ base85Rfc1924.toCharDecoder :=
  alnum.prefixHom base85Rfc1924 (by decide +kernel)

def crockfordToAlnumUpper : base32Crockford.toCharDecoder ⟶ alnumUpper.toCharDecoder :=
  base32Crockford.sub alnumUpper (by decide +kernel)

def bitcoinToAlnum : base58Bitcoin.toCharDecoder ⟶ alnum.toCharDecoder :=
  base58Bitcoin.sub alnum (by decide +kernel)

/-- An isomorphism of the Bitcoin and Flickr base58 decoders, as renamings both ways. -/
def bitcoinFlickrIso : base58Bitcoin.toInj ≅ base58Flickr.toInj where
  hom := base58Bitcoin.subInj base58Flickr base58_same_set.1
  inv := base58Flickr.subInj base58Bitcoin base58_same_set.2.1
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-! ## RFC 4648 §10 vectors through catalog tables -/

theorem base32_foobar :
    Base32.encode (base32Rfc4648.toRadix 5 rfl rfl) true "foobar".toUTF8.toList =
      "MZXW6YTBOI======" := by decide +kernel

theorem base32Hex_foobar :
    Base32.encode (base32Hex.toRadix 5 rfl rfl) true "foobar".toUTF8.toList =
      "CPNMUOJ1E8======" := by decide +kernel

theorem base64_foobar :
    Base64.encode (base64Std.toBase64 rfl rfl) true "foobar".toUTF8.toList = "Zm9vYmFy" := by
  decide +kernel

end Silmaril.Formats.Alphabets.Radix
