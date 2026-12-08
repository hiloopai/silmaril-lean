# Alphabet catalog

`Silmaril.Formats.Alphabets` holds exact, ordered alphabets as data, with membership,
coverage and lookup laws. They are objects of the decoder categories of
[`Silmaril.Formats.TextDecoder`](text-decoders.md). An alphabet with *n* symbols is an
injective decoder from `Fin n`. An inclusion or prefix between alphabets is a renaming.

Each table is either version-pinned to a public specification or marked as a
convention. Where only a secondary source is available, the documentation says so.

## Modules

| Module | Content |
|--------|---------|
| [Core](../../Silmaril/Formats/Alphabets/Core/Defs.lean) | `Ordered` (duplicate-free `Char` list) and `Graphemic` (duplicate-free nonempty strings: digraphs, marked letters). Provides `index?`, `mem`, `covers`, `coversRange`, `decode?`/`encode` and greedy `segment?`. |
| [Core.Thms](../../Silmaril/Formats/Alphabets/Core/Thms.lean) | Exact lookup (`index?_eq_some_iff`, `decode?_eq_some_iff`). Decoder objects `toCharDecoder`, `toPChar`, `toInj` and `valueDec`. Coverage reflection (`covered_toPChar`, `coversText_iff`, `coversNul_iff`, `coversCodeRange_of_coversRange`). Renamings `sub`, `subInj` and `prefixHom`. `nonempty_hom_iff` says a renaming exists exactly when the inventories are included. `charsToText_dec` and greedy-segmentation soundness (`spell_of_segment?`). |
| [Latin](../../Silmaril/Formats/Alphabets/Latin/Defs.lean) | `Letter` (inductive `A`–`Z`), `Letter ≃ Fin 26`, upper, lower and cased spellings. Ordered `upper`, `lower`, `cased`, `binary`, `octal`, `decimal`, `hexUpper`, `hexLower`, `alnumUpper`, `alnumLower` (base36) and `alnum` (base62). |
| [Radix](../../Silmaril/Formats/Alphabets/Radix/Defs.lean) | Base32: RFC 4648, base32hex, Crockford, z-base-32, Bech32, geohash. Base45 (RFC 9285). Base58: Bitcoin, Flickr, Ripple. Base64: RFC 4648 std and url, IMAP, bcrypt, crypt. Base85: Ascii85, RFC 1924, Z85. Adapters `toRadix` and `toBase64` into the existing RFC 4648 codecs, and `crockfordValue?`. |
| [Cldr](../../Silmaril/Formats/Alphabets/Cldr/Defs.lean) | CLDR 49 exemplar sets (main, auxiliary, index) for 34 European locales and for Arabic and Hebrew. Generated as [`Cldr.Data`](../../Silmaril/Formats/Alphabets/Cldr/Data.lean). |
| [Japanese](../../Silmaril/Formats/Alphabets/Japanese/Defs.lean) | Hiragana and katakana block inventories, gojūon (modern and historical), iroha, and the katakana shift. |
| [Semitic](../../Silmaril/Formats/Alphabets/Semitic/Defs.lean) | `Arabic.Letter` (an inductive of the 28 abjad letters only), hijāʾī and Mashriqi abjadī orders, abjad values, the basic block letters. `Hebrew.Letter` (22), final forms, gematria values. |
| [Phonetic](../../Silmaril/Formats/Alphabets/Phonetic/Defs.lean) | IPA (chart revised to 2015): pulmonic table entries, vowels, non-pulmonic, other symbols, diacritics, suprasegmentals and tones. A representative set of extIPA letters and diacritics. The VoQS 2016 chart as transcribed. |
| [Examples](../../Silmaril/Formats/Alphabets/Examples.lean) | Kernel-checked regressions: lookups, rejections, codec vectors, coverage and decoder objects. |

Each `Thms` module proves well-formedness and representative differences: sizes,
disjointness, code-range coverage, agreement with tables that already exist, and
ambiguities by language.

## Reuse instead of duplication

The catalog proves its tables equal to the ones the codecs already use, and adapts
the catalog tables into those codecs:

- `Base32.Alphabet.std` / `.hex`, `Base16.Alphabet.upper` / `.lower` and
  `Base64.Alphabet.std` / `.url` agree digit by digit with `base32Rfc4648.toRadix`,
  `base32Hex.toRadix`, `hexUpper.toRadix`, `hexLower.toRadix`, `base64Std.toBase64`
  and `base64Url.toBase64` (`Radix.Thms`).
- `Base58.Internal.alphabet` equals `base58Bitcoin`. Multibase's lowercase base32 table
  is `base32Rfc4648` mapped to lowercase.
- `Latin.Letter` is the carrier `Grammar.Alphabet.CaselessLatin = Fin 26`. Its
  spellings agree with `Grammar.Alphabet.CasedLatin`, and `decimal` agrees with
  `Grammar.Alphabet.Digit`.
- `crockfordRadix`, `zBase32Radix`, `bech32Radix`, `imapBase64` and `bcryptBase64` are
  new objects of the existing `Radix.Alphabet` and `Base64.Alphabet` APIs. The RFC
  4648 encoder and strict decoder run on them unchanged. A table fixes only the digits:
  Bech32 checksums, the crypt bit order and Crockford check symbols are outside it.

## Decoder-category adapters

These adapters use the `TextDecoder` foundation (#9723):

| Adapter | Category |
|---------|----------|
| `Ordered.toCharDecoder` | `CharDecoder` (source `Fin n`) |
| `Ordered.toInj` | `InjCharDecoder` |
| `Ordered.toPChar` | `PCharDecoder` (through `totalToPartial`) |
| `Ordered.valueDec` | `Decoder (Option ℕ)` (character to digit value) |
| `Graphemic.toStrDecoder`, `Graphemic.toInj` | `StrDecoder`, `InjDecoder String` |
| `Ordered.sub`, `Ordered.subInj`, `Ordered.prefixHom`, `Graphemic.sub`, `Graphemic.subInj` | renamings |
| `Ordered.coversCodeRange_of_coversRange`, `coversText_iff`, `coversNul_iff` | `CoversCodeRange`, `CoversText`, `CoversNul` |
| `Ordered.charsToText_dec` | `charsToText` |

Examples of renamings include `binary ⟶ octal ⟶ decimal ⟶ hexUpper ⟶ alnumUpper`,
`hexUpper ⟶ base32Hex ⟶ alnumUpper ⟶ base45`, `abjadi ⟶ hijai` and
`Hebrew.letters ⟶ Hebrew.withFinals`. `bitcoinFlickrIso` is an isomorphism in
`InjCharDecoder`. `crockfordValue?_not_injOnDom` gives a non-injective digit decoder,
and `isEmpty_hexLower_hexUpper` shows that no renaming exists in that direction.

## Versions, variants and ambiguities

- **Literal code points and sequences.** `Ordered` holds single scalar values.
  `Graphemic` holds items that may be digraphs (Czech `ch`, Hungarian `dzs`, Welsh
  `ll`), marked letters (Dutch `íj́`) or VoQS symbols (`V̰!`). Nothing is normalized,
  so precomposed `が` and `か` + U+3099 are different strings. Greedy longest-match
  segmentation is a convention, as `cy_segment_ng` shows.
- **Basic and extended.** CLDR main is the basic set and main plus auxiliary is the
  extended set. Unicode blocks (`hiraganaLetters`, `Arabic.basicLetters`,
  `Hebrew.withFinals`) are kept apart from the named orders inside them (gojūon,
  hijāʾī, the 22 base letters).
- **Padding is never a digit.** `pad_not_digit` covers every padded profile. Z85 uses
  `=` as a digit and has no padding (`z85_mem_eq`), so it has no `toRadix` object.
- **Ambiguity by language.** Examples: Romanian comma-below (main) against cedilla
  (auxiliary), Turkish dotless `ı`, `ö` shared by nine locales, German umlauts that
  are not index letters while Swedish `Ä` is, Polish main letters without `q v x`,
  IPA `ɡ` against `g`, `ː` against `:`, and the downstep `ꜜ` against the ingressive
  `↓`.
- **Order.** UTS #35 gives exemplar sets set semantics. The catalog keeps CLDR's file
  order but claims no collation from it. Gojūon, iroha, hijāʾī and abjadī are
  conventional orders. `iroha_perm` and `abjadOrder_perm` relate them.

## Sources

| Data | Source | Reproducibility | License |
|------|--------|-----------------|---------|
| European, Arabic and Hebrew exemplars | Unicode CLDR [release-49](https://github.com/unicode-org/cldr/tree/96e54b273d2da4ec6fbad350ba19ff23fa24a588), `common/main/<locale>.xml` | `scripts/alphabets/cldr.py` pins the commit and the SHA-256 of every file. `check` regenerates and compares. | Unicode License v3, [notice](../../NOTICES/unicode-cldr-49/LICENSE.md) |
| Code-point names | [UCD 17.0.0 `UnicodeData.txt`](https://www.unicode.org/Public/17.0.0/ucd/UnicodeData.txt), SHA-256 `2e1efc1dcb59c575eedf5ccae60f95229f706ee6d031835247d843c11d96470c` | `scripts/alphabets/ucd_names.py` checks every `-- U+XXXX NAME` data comment (407 lines). | Unicode License v3 |
| Basic Latin, digits | [RFC 20](https://www.rfc-editor.org/rfc/rfc20) §2, Unicode Basic Latin | no further source required | — |
| Base32/64 | [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648) §4–§7, §10 vectors; [RFC 3501](https://www.rfc-editor.org/rfc/rfc3501) §5.1.3 | the tables in the module documentation | — |
| Base45, base85 | [RFC 9285](https://www.rfc-editor.org/rfc/rfc9285) §4; [RFC 1924](https://www.rfc-editor.org/rfc/rfc1924) §4; [ZeroMQ 32/Z85](https://rfc.zeromq.org/spec/32/); Adobe PostScript Language Reference, 3rd ed. (`ASCII85Encode`) | | — |
| Other radix tables | [Crockford Base32](https://www.crockford.com/base32.html); z-base-32 (Zooko O'Whielacronx, 2002); [BIP 173](https://github.com/bitcoin/bips/blob/master/bip-0173.mediawiki); geohash.org; [Base58 note](../projects/base58.md) for Bitcoin; Flickr and XRP Ledger (Ripple) alphabets as published by those projects; OpenBSD `bcrypt.c`; glibc crypt | conventions from the projects that define them; no RFC exists | — |
| IPA | IPA chart, [revised to 2015](https://www.internationalphoneticassociation.org/content/ipa-chart), `IPA_Kiel.pdf` SHA-256 `c8203013c676b243959072234526d60b874851d0509a00fd7528f4e56c706787` | transcribed, every code point name-checked | chart CC BY-SA 3.0; only facts transcribed |
| extIPA | ICPLA, *extIPA Symbols for Disordered Speech* (revised to 2015), [`extIPA_2016.pdf`](https://www.internationalphoneticassociation.org/sites/default/files/extIPA_2016.pdf) SHA-256 `6efdcc9230cf9ec7f367f8e39c4626beaab460b81379ab35b85bdf29f3ce1a64`. The Unicode 14 letter encodings come from English Wikipedia, *Extensions to the International Phonetic Alphabet*, revision 1387317329 (secondary). | **representative**, name-checked | — |
| VoQS | Primary: Ball, Esling & Dickson (2018), JIPA 48(2), doi:10.1017/S0025100317000159 (**paywalled, not consulted**). Used: English Wikipedia, *Voice Quality Symbols*, [revision 1385721072](https://en.wikipedia.org/w/index.php?title=Voice_Quality_Symbols&oldid=1385721072), wikitext SHA-256 `c6900a2a288e803b1cfd16bbfd5f67d11ea8eb5db56ea8b2a57f0ea12ce2df3b`, checked against the Commons copy of the 2016 chart (SHA-1 `bf787b8cd514cabc83e968e459c8d31b690284e2`) | complete as transcribed (56 symbols) | — |
| Kana orders, abjadī, gematria | traditional orders and values | no normative specification; listed as conventions | — |

To regenerate and check:

```sh
python3 -I scripts/alphabets/cldr.py fetch /tmp/cldr49
python3 -I scripts/alphabets/cldr.py check /tmp/cldr49
curl -sfLO https://www.unicode.org/Public/17.0.0/ucd/UnicodeData.txt
python3 -I scripts/alphabets/ucd_names.py UnicodeData.txt
lake build --wfail Silmaril.Formats.Alphabets.Examples
```

## Residual gaps

- **extIPA** is representative only. It lacks the composite cells (base letter plus
  diacritic), the connected-speech and indeterminate-sound notation, the
  partial-voicing parenthesized diacritics (U+1ABB–U+1AC4) and the 2024 revision. The
  letter encodings rely on a secondary source.
- **VoQS** uses a secondary transcription. The transcription writes pharyngealized
  voice with U+02C1 but laryngo-pharyngealized voice with U+02E4. That inconsistency is
  recorded (`voqs_pharyngeal_marks`), not resolved.
- **Arabic**: the Maghrebi abjadī order and values are not encoded (no pinned source).
  Neither are Persian or Urdu alphabets beyond the CLDR auxiliary sets, nor
  positional shapes.
- **Hebrew**: the 500–900 final-form gematria variant is not encoded.
- **Japanese**: CLDR `ja` (which includes kanji) is not imported. Halfwidth katakana
  (U+FF65–U+FF9F) and the Katakana Phonetic Extensions (U+31F0–U+31FF) are not
  inventoried.
- **CLDR**: no collation. Item order is file order. Canonically equivalent decomposed
  input is not normalized before lookup. Locales outside the 36 listed, and the
  `punctuation` and `numbers` exemplar types, are not imported.
- **Radix**: only digit tables. No Bech32 checksum, generic base58/base85 codec or
  crypt bit order is added here.
- Not yet proved: a `TextDecoder` adapter for `Graphemic.segment?` as a string decoder
  `String → Option (List (Fin n))`, and equality of `Graphemic.spell` with
  `concatFunctor String`.
