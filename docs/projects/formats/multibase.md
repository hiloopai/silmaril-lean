# Canonical multibase dispatch

`Silmaril.Formats.Multibase.Defs` provides the pure API in
`Silmaril.Multibase`. `encode` takes a supported `Profile` and a byte list and
returns a `String`. `decode` takes a `String` and returns either the selected
profile and bytes or a `DecodeError`. `registry` and `lookup` expose the names
and statuses of the assigned and reserved code points in the pinned CSV.

## Source pins

| Source | Exact reference | SHA-256 of the source bytes |
| --- | --- | --- |
| IETF format proposal | [draft-multiformats-multibase-08](https://www.ietf.org/archive/id/draft-multiformats-multibase-08.txt), 20 August 2023, expired Internet-Draft (work in progress) | `7d1afaa878482d555bc7d3e0ebe7d5cce66c6cea758ef793d39fe1e0e0bbb015` |
| Upstream format and status vocabulary | [README.md at `d7406cdea189b82a0b3937f5737b440f5fa92f92`](https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/README.md) | `7bf3f47a9391eb8d8f1bb7e98ed5601da46a9859cb36351722bf563e8d7ed3f0` |
| Machine registry | [multibase.csv at the same commit](https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/multibase.csv) | `3954556dc4c3945f4bae17089a72ed94f1ece1934ecbf2426265694edfa76a05` |

The upstream README applies CC BY-SA 3.0 to its documentation, including
the CSV, © 2016 Protocol Labs Inc. It states MIT for code. The Internet-Draft
carries the IETF Trust and authors' 2023 copyright under BCP 78 and the Trust
Legal Provisions, including the Revised BSD terms for extracted code
components. This implementation uses registry facts and independent tests.
It vendors no upstream prose, registry file, code, or fixture data.
[Upstream licensing statement](https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/README.md#license) · [IETF Trust Legal Provisions](https://trustee.ietf.org/documents/trust-legal-provisions/)

The README's framing uses one Unicode code point. The Internet-Draft
calls it the first byte and illustrates ASCII prefixes. The CSV governs identifier
assignments and statuses here, including its reservation of NUL, which the
older draft proposed for identity. The API operates on Lean `String` and
consumes one Unicode scalar. NUL is distinct from the ASCII digit `0`, and
`🚀` is one recognized prefix. Text transport decoding is outside this API.

## Coverage

| Prefix | Registry name | Registry status | Canonical payload in this slice |
| --- | --- | --- | --- |
| `f` / `F` | base16 / base16upper | final | RFC 4648 §8, lower / upper ASCII hex |
| `b` / `B` | base32 / base32upper | final | RFC 4648 §6, lower / upper, unpadded |
| `c` / `C` | base32pad / base32padupper | draft | RFC 4648 §6, lower / upper, padded |
| `v` / `V` | base32hex / base32hexupper | experimental | RFC 4648 §7, lower / upper, unpadded |
| `t` / `T` | base32hexpad / base32hexpadupper | experimental | RFC 4648 §7, lower / upper, padded |
| `z` | base58btc | final | Raw Bitcoin Base58, one `1` per leading zero byte |
| `m` | base64 | final | RFC 4648 §4, standard alphabet, unpadded |
| `M` | base64pad | experimental | RFC 4648 §4, standard alphabet, padded, single line |
| `u` | base64url | final | RFC 4648 §5, URL alphabet, unpadded |
| `U` | base64urlpad | final | RFC 4648 §5, URL alphabet, padded |
| `0`, `Z`, `p`, `🚀` | base2, base58flickr, proquint, base256emoji | experimental | Unsupported |
| `7`, `9`, `h`, `k`, `K`, `R` | base8, base10, base32z, base36, base36upper, base45 | draft | Unsupported |
| NUL, `1`, `Q`, `/` | — | reserved | Unsupported |

The pin defines a deprecated status and assigns it to zero rows. The
canonical language uses the case for each prefix demonstrated by the pinned
upstream canonical examples. The upstream compatibility examples also accept
mixed-case Base16 and Base32 payloads. This slice treats those spellings as
noncanonical. Its `M` profile uses the single-line padded spelling in the
format examples. Wrapped MIME text, whitespace, optional-padding aliases,
nonzero unused bits, and foreign alphabet characters fail strict decoding.
[Canonical examples](https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/tests/basic.csv) · [Compatibility examples](https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/tests/case_insensitivity.csv) · [RFC 4648 §§3–8](https://www.rfc-editor.org/rfc/rfc4648#section-3)

- `missingPrefix` identifies an empty string. A supported prefix alone encodes
  the empty byte list. In any nonempty string the first scalar is interpreted
  as a prefix, including when the caller supplies bare payload text.
- `unknownPrefix code` identifies a scalar absent from the pin.
- `unsupportedPrefix code` identifies a known but unavailable or reserved row,
  before inspecting its payload.
- `malformedPayload profile` identifies a spelling outside the canonical
  language of a supported profile, including well-formed noncanonical aliases.

## Checked contracts

`Silmaril.Formats.Multibase.Thms` proves `decode_encode` for every profile and
byte list and `decode_eq_ok_iff` for every input, profile and byte list. The latter
characterizes success as equality with the full, prefixed canonical encoding.
The proofs compose the existing exact Base16, Base32, Base58 and Base64
decoders. The lowercase Base32 variants instantiate the same generic codec
with alphabets derived from the RFC 4648 digit tables. The uppercase Base32
and all Base64 variants use the corresponding canonical profile APIs.
The registry's code points are unique, and a supported lookup recovers exactly
the profile assigned to that code point.
[Checked contracts](../../../Silmaril/Formats/Multibase/Thms.lean) · [Raw Bitcoin Base58](base58.md)

The kernel-checked examples exercise all 15 supported profiles, leading zeros,
empty payloads, bad case, alphabet, padding and unused bits, and both known
and unknown multibyte prefixes. The build consumes local Lean definitions and
examples.

```sh
lake build --wfail +Silmaril.Formats.Multibase.Examples
```
