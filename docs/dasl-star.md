# STAR: STreaming ARchives

Specification covered: DASL STAR (`dasl-star` in `references.bib`), maturity "Hot New Stuff" and
marked "Not stable yet!". The pinned source is `star.html` at `dasl.ing/dasl.ing` commit
[`c0f107f53b23570e1d99261472fabae1dbc06148`](https://tangled.org/dasl.ing/dasl.ing/blob/c0f107f53b23570e1d99261472fabae1dbc06148/star.html)
(2026-12-01). The raw file
(<https://tangled.org/dasl.ing/dasl.ing/raw/c0f107f53b23570e1d99261472fabae1dbc06148/star.html>)
is 7981 bytes with SHA-256 `1dc8fe49f7eaa2c4775f7a5d5623e8bb8dea7b6e0bb833673bbf30c9c124c32f`.
A `git fetch` of that commit gives the same bytes, git blob
`4dad09f2de0c9a0e0d9014542bd8e27408d67536`.

At the same commit, the spec's `[[varint]]` reference resolves to multiformats
`unsigned-varint` (`bibliography.json`). The normative text of `drisl.html` is the same as in
the DRISL revision of 2026-10-22 that `Cbor.Drisl` follows: the only later change adds a
test-suite `<meta>` link.

```lean
import Silmaril.Formats.Dasl.Star.Thms     -- parser, renderer, codec theorems
open Silmaril.Formats.Dasl.Star
```

| Module | Contents |
| --- | --- |
| `Silmaril.Formats.Dasl.Star.Defs` | `magic`, `Archive`, `Error`, `readChunk?`, `parseMetadata`, `step?`, `parseWith?`/`parse?`, `renderWith?`/`render?`, `Limits`, `parseLimited?`, `mediaType`, `fileExtension` |
| `Silmaril.Formats.Dasl.Star.Thms` | the theorems listed below |
| `Silmaril.Formats.Dasl.Star.Examples` | hand-written fixtures; each rejection names its `Error` |
| `Silmaril.Formats.Dasl.Star.Interop` | all 56 `cobalt/star` interop vectors |
| `Silmaril.Proofs.Formats.Dasl.Star.*` | varint exactness, codec inverse, CAR magic |

## Reused modules

- **CAR** (`Silmaril.Formats.Car`): the nine-byte minimal varint (`readVarint`, `readLength?`,
  `writeVarint`, `framed?`) and `entry?`. STAR and CAR share the same length-prefix rule.
  `Proofs.Formats.Dasl.Star.Varint` proves that this reader accepts exactly `writeVarint n` for
  `n < 128 ^ fuel`. Before this change, the CAR library had tests for the reader but no proof.
- **CBOR/DRISL** (`Silmaril.Formats.Cbor`, `Cbor.Drisl`): `decode`, `Value.encode`, `Drisl.ok`,
  `Drisl.check_iff` and `Drisl.value_unique`. These cover the metadata's type restrictions and
  deterministic encoding. The DRISL profile is a parameter of `parseWith?` and `renderWith?`.
  `parse?` and `render?` fix `Drisl.Profile.drislExactCid` (DASL CIDs in tag 42, nothing after a
  CID's digest), as DASL CAR does. The exact CID boundary is the library's stated assumption.
  It is not a STAR rule.
- **DASL CAR** (`Silmaril.Formats.Dasl.Car`): it appears only in `daslCar_parse?_magic`.

Not used, because STAR does not touch them at this revision:

- **CAS stores, typed lookup:** STAR "is not content addressed and has no format-level CIDs".
- **MASL, AT Protocol:** they would interpret `$type` or the pairs, and that is an Application
  Profile.
- **Query, schema and JSON Schema/MASL bridge modules:** STAR does not use them.

This work does not overlap with the FISL (#9530), RASL (#9532) or TP Data lanes.

## Theorems (`Star.Thms`)

| Theorem | Statement |
| --- | --- |
| `parseWith?_renderWith?` | `renderWith? p a = some b → parseWith? p b = .ok a` |
| `renderWith?_parseWith?` | `parseWith? p b = .ok a → renderWith? p a = some b`: every accepted byte string is the rendering of its archive |
| `parseWith?_injective`, `renderWith?_injective` | one encoding per archive, one archive per encoding |
| `renderWith?_isSome_iff` | rendering requires only allowed metadata with a text `$type` and lengths `< 2^63` |
| `parseWith?_metadataOk` | accepted metadata is allowed DRISL with a text `$type` |
| `parseWith?_append` | an accepted archive followed by any non-empty bytes is rejected |
| `step?_renderPair` | the streaming step reads back exactly one rendered pair |
| `car_parse?_magic`, `daslCar_parse?_magic` | no CAR file (any `Car.Format`, and DASL CAR) begins with `magic` |
| `parseLimited?_default`, `parseLimited?_eq` | without limits the limited parser is `parseWith?`; with limits it can only reject |

## Rule inventory and coverage

Each sentence of the pinned source with normative or checkable content is listed here, in
source order. Class: **R** is a defined rule, **I** is informative or descriptive, **U** is
underspecified or depends on a TODO, and **T** is the spec's own TODO.

| # | Source (section: statement) | Class | Lean coverage |
| --- | --- | --- | --- |
| 1 | Abstract: key-value pairs in a flat stream, with header metadata | I | `Archive` (`metadata`, `pairs`) |
| 2 | Abstract/Intro: application profiles define additional validations, keyed by `$type` | T | Not modelled (see 30) |
| 3 | Intro: not content addressed, no format-level CIDs | I | Nothing in STAR hashes or resolves. DRISL links may still appear inside the metadata (`Examples`, `linkType`) |
| 4 | Intro: data pairs instead of blocks; order is significant | R | `Archive.pairs : List Pair`, `renderWith?_injective`; fixture "non-sorted key order" |
| 5 | Intro: STAR "can losslessly encode any CAR … see Application Profiles below for an example" | U | Not formalized. The promised example is in the TODO section, and an encoding would have to invent a profile |
| 6 | Format: magic, length-prefixed metadata map with `$type`, zero or more pairs (`01`, key, value), final `00` | R | `parseWith?`, `step?`, `parsePairs`, `renderWith?`; theorems above |
| 7 | Format: the layout diagram | I | Matches `renderWith?`: `magic ++ framed meta ++ pairs ++ [00]` |
| 8 | Magic: `2A 6C 01 00`, ASCII `*l`, version 1, null byte | R | `magic`; `Examples`: `magic = "*l".toUTF8 ++ [01, 00]`; `badMagic` fixtures |
| 9 | Magic: "always distinct from the first bytes of a CAR file" | R | `car_parse?_magic` (every `Car.Format`), `daslCar_parse?_magic` |
| 10 | Length-prefixing: unsigned varints counting the following bytes, prefix excluded | R | `readChunk?`, `Car.framed?`; `readChunk?_frame`, `readChunk?_eq` (proofs) |
| 11 | Metadata: a DRISL-encoded map with exactly the size of its length prefix | R | `parseMetadata` (decode, `Drisl.ok`, re-encoding equals the bytes); fixtures "too-short length prefix", "trailing nul padding" |
| 12 | Metadata: `$type` is the only reserved and required key | R | `typeOf?`, `metadataOk`; `missingType` fixtures. Other keys, including `$`-prefixed ones, are accepted (interop "additional meta key with $-prefix") |
| 13 | Metadata: the value of `$type` must be a text string | R | `typeOf?` matches `.text`; DRISL requires well-formed UTF-8 (fixture: non-UTF-8 `$type` rejected) |
| 14 | Metadata: the meaning of `$type` is under Application Profiles | T | Not modelled. `Archive.type?` exposes the bytes only |
| 15 | Metadata: arbitrary DRISL metadata at other keys | R | `metadataOk` keeps every allowed entry; fixtures with extra keys, arrays, a tag-42 CID and a float; NaN and a codec-`51` CID are rejected |
| 16 | Pairs: a control byte follows the metadata and each pair: `01` (pair follows) or `00` (end) | R | `step?`; fixtures `badControl`, `missingEnd` |
| 17 | Pairs: a length-prefixed key, then a length-prefixed value; exactly one of each | R | `step?`; fixtures "present key no value", "empty key no value" |
| 18 | Pairs: duplicate keys and empty keys and values are permitted | R | `renderWith?_isSome_iff` (no key constraint), `parseWith?_renderWith?`; fixtures |
| 19 | Pairs: nothing may follow the terminating `00` | R | `parseWith?_append`; fixtures `trailingBytes` |
| 20 | Any parser error is fatal for the entire archive | R | `parseWith? : Bytes → Except Error Archive` never returns part of an archive; `parseLimited?` keeps that shape |
| 21 | No data-pair-level integrity checks; see Application Profiles | I/T | Nothing to check; no integrity profile is invented |
| 22 | Ordering: serializers and parsers must emit pairs in the order provided or encoded | R | `renderWith?` maps `pairs` in order; `parsePairs` / `step?` read in byte order; `parseWith?_renderWith?`, `renderWith?_parseWith?` |
| 23 | Encoding is deterministic where contents and order are | R | `renderWith?` is a function; `renderWith?_parseWith?` and `parseWith?_injective` give one encoding per archive |
| 24 | Varints are at most 9 bytes (63 bits) and minimal: only `0` may end in `00` | R | `Car.readLength?` (fuel 9, rejects a final `00` continuation); `readVarint_eq` / `readVarint_writeVarint` (proofs); interop varint fixtures |
| 25 | Many LEB128 parsers are non-compliant; lax parsing is a security risk | I | Explains 24 |
| 26 | Metadata must follow DRISL's type restrictions and deterministic encoding | R | `parseMetadata` uses `Drisl.ok` and the re-encoding check; fixtures for non-text keys, duplicate keys, key order and NaN |
| 27 | Generic CBOR parsers may not comply | I | Explains 26 |
| 28 | No format-level size limits for metadata, keys or values | R | `renderWith?_isSome_iff`: the only bound is the varint range `< 2^63` (rule 24) |
| 29 | Parsers may impose reasonable maximums; applications may configure stricter limits | R (permission) | `Limits`, `parseLimited?`; `parseLimited?_default`, `parseLimited?_eq`; fixtures |
| 30 | Application profiles: "TODO" | T | Not modelled, by design |
| 31 | Not stable yet: maturity, and links to vectors, STAR-lite, feedback, proposal, slides, notes, `cobalt/star` | I | Vectors: see below. STAR-lite and atproto profiles are not part of this spec |
| 32 | Appendix: media type `application/vnd.dasl.star`, extension `.star` | R | `mediaType`, `fileExtension` |

## Interop vectors

- **`cobalt/star` (`cobalt-star`).** Commit `47e1bbde88e401417e329d4e922e5f9963c50cf4`, the Go
  implementation the spec links. All 56 vectors in its `star/testdata` are in
  `Star.Interop` and checked by `decide`:
  - all 19 valid vectors are accepted, with their `$type` and their pairs in order;
  - all 32 invalid vectors and all 5 invalid-varint vectors are rejected.
- **The set the spec links (`star-interop-v0`).** `microcosm.blue/star`, branch `interop`, commit
  `3c761110b5868cde64b4e04ce8a122cf93226bed` (2026-10-21). It predates the 2026-11-03 change
  "star: simple framing" and has no `01` or `00` control bytes, so the pinned text rejects every
  one of its valid vectors. `Examples` records two of them: the minimal one fails with
  `missingEnd`, and the one-empty-pair one with `trailingBytes`. Upstream should update the
  spec's link or the vectors.

## Limits of this formalization

- **No Application Profiles.** Profiles, the meaning of `$type`, the CAR embedding, integrity
  schemes and STAR-lite are not formalized, because the pinned source leaves them as a TODO.
- **Only rejection is checked on invalid vectors.** The vectors do not name an error, so the
  interop fixtures check rejection alone. `Examples` names the expected error for each rule.
  The library has no DRISL-to-JSON conversion, so valid vectors check `$type` and the pairs but
  not the other metadata entries.
- **Fixed default profile.** The default DRISL profile assumes an exact CID boundary. Use
  `parseWith?` with another `Drisl.Profile` to drop that assumption.
- **No IO.** Streaming is the pure step function `step?`; there is no IO reader.
