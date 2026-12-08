# Unicode encodings: code points, UTF-8/16/32, WTF-8/16, compact strings

Import the headers under [`Silmaril/Formats/Unicode/`](../../Silmaril/Formats/Unicode/):
`CodePoint`, `UTF8`, `UTF16`, `UTF32`, `WTF8`, `Compact` and `Punycode` (each a `Defs` and a
`Thms`). The Canonical ABI bridge is
[`Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Thms`](../../Silmaril/Wasm/Component/Reference/ABI/String/Unicode/Thms.lean).
Test vectors are in [`Silmaril.Formats.Unicode.Tests`](../../Silmaril/Formats/Unicode/Tests.lean).

## What already existed, and what this adds

| existing module | what it gives | how it is reused |
|---|---|---|
| `Formats.Utf8` | Table 3-7 as a regular language; bridge to core `String.utf8EncodeChar`/`fromUTF8?` | strict UTF-8 is proved equal to it (`UTF8.decodeStrict_isSome_iff`, `decodeStrict_eq_fromUTF8?`) |
| `Formats.Utf16` | well-formed code units, `Endian`, `serialize`/`units`, `language`, `schemeLanguage` | byte order and code-unit reading are reused; strict UTF-16 is proved equal to `WellFormedUnits` and `language e` |
| `Encoding.Unicode` | string carriers for UTF-8/UTF-16/Latin-1 | untouched (a different, `String`-level API) |
| `Encoding.Punycode` | RFC 3492 on `List Nat`, `decode ∘ encode = id`, §7.1 samples | adapted to `CodePoint` (`Formats.Unicode.Punycode`), not re-implemented |
| `Wasm.Component.Reference.ABI.String` | Canonical ABI `a25fc0b` codecs, `utf16_tag`, load/store plans | proved to be instances of `UTF8`, `UTF16` and `CompactString` |

The gaps it fills: none of these modules had **code points** (surrogates included), a
**generalized UTF-8** decoder, a **single-codeword stream** decoder, **WTF-8/WTF-16**, **UTF-32**,
**BOM-stripping scheme decoders** (the existing `schemeLanguage` is a membership predicate only),
or a statement of what the `latin1+utf16` tag means independent of Wasm memory.

ASCII and Latin-1 decoders are left to the planned `Silmaril.Formats.TextDecoder` foundation
(`asciiDec`, `latin1Dec`); `CompactString.latin1Chars` is only the Latin-1 payload of a compact
string. Nothing here depends on the foundation. Its `PCharDecoder`/`ByteTextDecoder` shapes
match `UTF8.decodeOneStrict : List UInt8 → Option (Char × List UInt8)` and
`UTF8.decodeStrict : List UInt8 → Option (List Char)` (and the UTF-16/32 analogues), so the
bridge can be added in a later, separate change.

## Values: `Char` is not a code point

Lean's `Char` is a Unicode scalar value: a `UInt32` below `D800` or in `E000..10FFFF`. A lone
surrogate `D800..DFFF` is not a `Char`. `CodePoint` is any number below `110000`.
`CodePoint.ofChar` embeds the scalars, and `CodePoint.toChar?` is its partial inverse (`none`
exactly on surrogates). Every fidelity-preserving encoding (generalized UTF-8, WTF-8, WTF-16)
works on `CodePoint`. Its scalar-only views have separate names:

* `toScalars?`: exact, and `none` as soon as one surrogate is present;
* `toScalarsLossy`: each surrogate becomes `U+FFFD`. It is not injective.

## Factorization through `Nat`

```
Char ──toNat──▶ Nat (< 110000) ──UTF8.encodeNat──▶ List UInt8      (Table 3-6, 1..4 bytes)
                               ──UTF16.encodeNat─▶ List UInt16     (Table 3-5, 1..2 units)
                               ──UTF32.encodeNat─▶ UInt32          (D90, 1 unit)
CodePoint ──val──▶ Nat
```

* `UTF8.encodeNat` is Lean core's arithmetic, so `UTF8.encodeChar c = String.utf8EncodeChar c`
  holds by `rfl`. It is a prefix code: the lead byte gives the width, and continuation bytes
  are `80..BF`. It is not a base-128 varint like unsigned LEB128, where each byte carries a
  "more follows" bit. Here the lead byte announces the length, and overlong (non-minimal)
  forms are ill-formed.
* Strict UTF-8/16/32 is the encoder restricted to scalar values. Generalized UTF-8 and WTF-16
  apply the same encoder to every code point.
* Decoders: `UTF8.decodeOne` reads one codeword (generalized) and returns the rest of the
  stream; `decodeOneStrict` does the same for strict UTF-8. `UTF8.decode` and `decodeStrict`
  read whole strings. UTF-16 has `decodeOne` (strict, one codeword) and `decode?` (strict,
  whole string); UTF-32 has `decodeUnit?` and `decode?`. Each decoder has an `_eq_some_iff`
  theorem: it succeeds exactly on encodings and returns their preimage.

## Representation maps, with their domains

| map | domain | image / canonicality | theorem |
|---|---|---|---|
| `CodePoint.ofChar : Char → CodePoint` | all | the non-surrogates | `toChar?_eq_some_iff` |
| `UTF8.encode` (generalized) | all code-point lists | generalized UTF-8; injective | `decode_eq_some_iff` |
| `UTF8.encodeChars` (strict) | scalar strings | Table 3-7 language | `decodeStrict_eq_some_iff`, `decodeStrict_isSome_iff` |
| `UTF16.toCodePoints` (WTF-16 view) | **all** `List UInt16` | exactly the `PairFree` code-point lists | `toCodePoints_eq_iff` |
| `UTF16.encode` | all code-point lists | inverse of `toCodePoints` **only on `PairFree`** (`[D800, DC00]` and `[10000]` collide) | `toCodePoints_encode_iff` |
| `UTF16.encodeChars` (strict) | scalar strings | `Utf16.WellFormedUnits` | `decode?_eq_some_iff`, `decode?_isSome_iff` |
| `WTF8.ofWTF16` | **all** `List UInt16` | well-formed WTF-8; bijective | `toWTF16?_eq_some_iff`, `ofWTF16_isWellFormed` |
| UTF-8 ⊂ WTF-8 | scalar strings | `WTF8.decode? (encodeChars cs) = some (cs.map ofChar)` | `decode?_encodeChars` |
| `WTF8.toScalars?` | WTF-8 | succeeds exactly on UTF-8 (= `UTF8.decodeStrict`) | `toScalars?_eq_decodeStrict` |
| `WTF8.concat` | WTF-8 × WTF-8 | WTF-16 concatenation; byte `++` unless the junction is high·low | `toWTF16?_concat`, `concat_eq_append` |
| `UTF16.encodeBytes e` / `decodeBytes e` | scalar strings | `Utf16.language e`; an initial `FE FF`/`FF FE` is text (D96–D97) | `decodeBytes_eq_some_iff`, `decodeBytes_isSome_iff` |
| `UTF16.encodeSchemeBOM e` | scalar strings | read back by `decodeScheme` (D98) | `decodeScheme_encodeSchemeBOM` |
| `UTF16.encodeBytes .big`, no BOM | scalar strings **not starting with `U+FEFF` or `U+FFFE`** | read back by `decodeScheme` | `decodeScheme_encodeBytes_big` |
| `UTF32.encodeBytes .big`, no BOM | scalar strings **not starting with `U+FEFF`** (`U+FFFE` is safe in UTF-32) | read back by `UTF32.decodeScheme` (D101) | `UTF32.decodeScheme_encodeBytes_big` |
| `CompactString.encode` | scalar strings | Latin-1 if all `< U+0100`, else UTF-16; unique among `Canonical` forms | `decode?_encode`, `eq_encode` |
| `Punycode.encode` (code points) | all code-point lists | ASCII; injective | `decode?_encode`, `toNat_lt_of_mem_encode` |

**WTF-8 adjacency.** WTF-8 is generalized UTF-8 of a `PairFree` code-point list. A high
surrogate followed by a low surrogate must be written as the four-byte supplementary code point.
So `ED A0 BD ED B2 A9` is generalized UTF-8 but not WTF-8, and byte concatenation of
`ED A0 BD` with `ED B2 A9` leaves WTF-8. `WTF8.concat` gives `F0 9F 92 A9`, as spec §6.5
requires (see the tests).

## Component Model `latin1+utf16`

`CompactString` is the payload, `latin1 bytes` or `utf16 units`, with the tag bit `2 ^ k`.
`taggedLength` sets the bit for UTF-16, `payloadLength` gives the byte count, and `ofPayload?`
reads a payload back (`ofPayload?_payload`, for counts below the tag). The bridge proves the
following about the `a25fc0b` transcription:

* `utf16Tag a = 2 ^ utf16TagBit a` (`31` or `63`). `isUtf16Tagged`, `untagUtf16` and
  `tagUtf16` are the `CompactString` operations.
* The UTF-16 codec is strict UTF-16LE (`utf16DecodeUnits?_eq`, `utf16Decode?_eq`), so a lone
  surrogate traps: component strings are scalar strings, not WTF-16. The UTF-8 codec is strict
  UTF-8 (`utf8Decode?_eq`).
* Loading: the tag bit picks the codec and the byte length, and the bytes decode as
  `ofPayload?` reads them (`decode_loadRange_latin1Utf16`).
* Storing: every store into `latin1+utf16` returns the tagged length of the canonical form
  `CompactString.encode` (`storeStringIntoRange_latin1Utf16_taggedCodeUnits`, for values meeting
  the reference's assertions). Not proved: the bytes left in memory by `StorePlan.run` equal
  `CompactString.payload` (the in-place inflate and deflate loops).

## Pinned sources

| key (`references.bib`) | revision | SHA-256 of the retrieved file |
|---|---|---|
| `unicode-16-ch03` | Unicode 16.0.0, Chapter 3 (HTML) | `5f74c3cd794f207693d70ed239d285548557dfe4d474fd707c0d70994e708f5b` |
| `wtf8-spec` | `SimonSapin/wtf-8@5c48b9fc` `index.html` (same normative text as <https://wtf-8.codeberg.page/>) | `78107a06db1255528aaa36525d3570c8b668eaa3d4719c3365e09c1f9846652b` |
| `component-model-canonical-abi` | `WebAssembly/component-model@a25fc0b3` `design/mvp/canonical-abi/definitions.py` | `f87de79414e859ff6af911abf8d58610a42b93a0b890f96048a35467d957d078` |
| (same) | `design/mvp/CanonicalABI.md` | `f963ec2b21ea2514b713e33600246ddb4f3595e88d40c0cd1f83730a5876a0a2` |
| `rfc3629` | RFC 3629 | `a2a3a39457d30420c812f87a38cc2b9194832f6982ef17e619de7d816879d6a6` |
| `rfc2781` | RFC 2781 | `e3fed703a962e1e8a1740fef500d1908df3eca2d80de8bad012835f0ae75b502` |
| `rfc3492` | RFC 3492 | `d1848b1b4f01e20708a64f42394e5f4b840141935bed7f09ad7baeb6693b8772` |

The vectors in `Tests.lean` come from these sources: Unicode Table 3-4 in all three forms,
the D98 and D101 scheme serializations, the Table 3-6/3-7 boundaries, RFC 3629 §7, and WTF-8
§4.2, §6, §6.4 and §6.5.

## As `Formats.TextDecoder` decoders

`Silmaril.Formats.Unicode.TextDecoder` (namespace `Silmaril.Formats.Unicode.Decoders`) states
these encodings in the interface of [text-decoders.md](text-decoders.md) and ties the foundation's
decoders to them:

| foundation | equals | note |
|---|---|---|
| `utf8Dec` | `utf8StrictDec` | strict UTF-8 via `String.fromUTF8?` |
| `utf8Codeword` | `Decoders.utf8Codeword` | exactly one strict codeword |
| `utf16Dec be` | `utf16BytesDec (if be then .big else .little)` | no byte-order-mark handling: `FF FE` is `U+FEFF` |
| `uint32Char` | `UTF32.decodeUnit?` | |
| `natChar n` | `(CodePoint.ofNat? n).bind CodePoint.toChar?` | codespace, then the scalar projection |

The new decoders are `utf16SchemeDec` and `utf32SchemeDec` (BOM schemes, D98/D101),
`utf32BytesDec`, `utf16Codeword`/`utf16CodewordDec`, `utf32UnitDec`, `wtf8StrictDec` (which equals
`utf8StrictDec`) and `wtf8LossyDec` (where `PDec.of utf8Dec ≤ PDec.of wtf8LossyDec`). Punycode is
a whole-string transformation, so it stays the string adapter `Formats.Unicode.Punycode`, built
on `Silmaril.Encoding.Punycode`.

## Checking

```sh
lake build --wfail Silmaril.Formats.Unicode.Tests \
  Silmaril.Formats.Unicode.TextDecoder.Thms \
  Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Thms
scripts/check-layout.sh
```

All vectors use `decide +kernel`. There are no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`, and no `native_decide`.

## Not covered

* Unicode §3.9 "U+FFFD substitution of maximal subparts" (Table 3-8 and onward): the decoders
  here reject ill-formed input instead of replacing it. There is no WHATWG `TextDecoder`
  replacement mode.
* CESU-8, Modified UTF-8 (Java's `C0 80` for `U+0000`), UTF-7, UTF-EBCDIC, GB 18030 and other
  legacy encodings.
* IDNA (UTS #46, RFC 5891) and Punycode's mixed-case annotation; `Punycode.decode?` accepts any
  code point Bootstring can produce, surrogates included.
* The equation "the spec's §6.1 WTF-8 encoder on arbitrary code points = `ofWTF16 ∘
  UTF16.encode`" is stated in a comment, not proved.
* Performance: the definitions are list-based specifications, not fast implementations.
