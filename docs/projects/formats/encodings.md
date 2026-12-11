# Encoding building blocks

Small, reusable byte and text encodings with proofs in `Silmaril/Encoding` and
`Silmaril/Formats`. Each item lists what is proved and what is checked on examples.

| Piece | Standard | Proved | Checked |
| --- | --- | --- | --- |
| `RadixFacts` | the generic radix-2^k group codec behind RFC 4648 | the strict group decoder accepts exactly the encoder's output, for any byte count; non-zero pad bits are rejected | |
| `Base32` (`std`, `hex`) | RFC 4648 §6, §7 | `decode?_eq_some_iff` (exact), `encode_injective`, `length_encode` | all §10 vectors; rejection of bad padding, pad bits and characters |
| `Base16` (`upper`, `lower`) | RFC 4648 §8 | exact strict decoder, injectivity, length; `decodeAnyCase?` (case-insensitive, a separate function) | §10 vectors |
| `Base64` (`standardPadded`, `standardUnpadded`, `urlPadded`, `urlUnpadded`) | RFC 4648 §4, §5 | round trip and exact acceptance in each profile, plus exact acceptance of either padding spelling in the compatibility decoder | §10 vectors, both alphabets, and rejection of bad lengths, padding, characters and unused bits |
| `Ascii` | RFC 20 | character classes; case mapping laws (idempotence, `toLower ∘ toUpper = toLower`); case-insensitive equality is an equivalence; byte codec is exact; ASCII strings are their own UTF-8 encoding (`utf8_of_isAsciiStr`) | |
| `Punycode` | RFC 3492 (Bootstring with the Punycode parameters) | `decode (encode cs) = some cs` for every code-point list, via the variable-length integer layer and the insertion layer; `encode` is injective with ASCII output; `adapt` bounds | all 19 §7.1 samples, both directions |
| `Bwt` | Burrows–Wheeler (SRC report 124), move-to-front, bzip2's RUNA/RUNB zero runs | `ibwt (bwt s) = s` for every string, periodic ones included (LF-mapping lemma); the last column is a permutation of the input; MTF and zero-run round trips | `banana`, `abracadabra` |

## Base64 API

Import `Silmaril.Formats.Base64.Defs` for the pure functions in `Silmaril.Base64`
or `Silmaril.Formats.Base64.Thms` for their laws. `Profile.encode` takes
`List UInt8` and returns `String`. `Profile.decode?` takes `String` and returns
`Option (List UInt8)`. `some []` represents empty input and `none` represents
malformed input. The low-level `Base64.decode? .std true` selects the same
decoder as `Profile.standardPadded.decode?`. `Base64.decodeChars` is available
for callers that already have `List Char`.

The standard profiles use `+` and `/`. The URL profiles use `-` and `_`.
For a partial final group, the padded profiles require exactly two `=` signs
after a one-byte tail or one after a two-byte tail. Use unpadded profiles when
the referring specification permits omitted padding. Each strict profile
requires zero unused bits and rejects foreign alphabet characters, whitespace
and misplaced padding. [RFC 4648 §§3–5](https://www.rfc-editor.org/rfc/rfc4648#section-3)

`Base64.decodeOptionalPadding?` is for callers that explicitly permit either
padding spelling with one chosen alphabet. Its acceptance theorem is the
union of the padded and unpadded encoder images for that alphabet. The
strict profile laws characterize acceptance as equality with `Profile.encode`
and prove that decoding an encoded byte list recovers that list. Run the
kernel-checked examples with
`lake build --wfail +Silmaril.Formats.Base64.Examples`.
[Profile laws](../../../Silmaril/Formats/Base64/Thms.lean) · [RFC 4648 §10](https://www.rfc-editor.org/rfc/rfc4648#section-10)

[Canonical multibase](multibase.md) adds checked prefix dispatch over these codecs.
[Encoded byte literals](../../encoded-byte-literals.md) apply these profiles at Lean elaboration time.

## Planned codec increments

- Use the existing `Base32` implementation for standard and extended-hex
  profiles. Specify case and padding per profile and reuse the round-trip and
  exactness laws. The CID path already supplies a lowercase unpadded alphabet.
  [Base32](../../../Silmaril/Encoding/Base32.lean) · [CID profile](../../../Silmaril/Formats/Cbor/Drisl/Cid/Defs.lean) · [RFC 4648 §§6–7](https://www.rfc-editor.org/rfc/rfc4648#section-6)
- Add raw Bitcoin Base58 with the Bitcoin alphabet and one leading `1` per
  leading zero byte. Use strict alphabet validation and test leading zeros
  and empty input. Base58Check is a separate format.
  [Bitcoin Core reference](https://github.com/bitcoin/bitcoin/blob/32efe850438ef22e2de39e562af557872a402c31/src/base58.cpp#L18-L126)

## Other planned work

- **IDNA** (ToASCII/ToUnicode, UTS #46 mapping, the `xn--` label rules beyond the prefix).
  `Punycode.aceLabel` only prepends `xn--`.
- **Punycode mixed-case annotation** (RFC 3492 Appendix A).
- **bzip2 itself**: the RLE1 stage, the Huffman coding of MTF/zero-run symbols with up to 6
  tables and selectors, block CRCs, and the stream container. `Bwt/Defs.lean` lists the
  steps.
- Efficient BWT construction (suffix sorting). The specification sorts all rotations.

Crypto primitives, Diffie–Hellman and X.509 belong to the crypto track.
