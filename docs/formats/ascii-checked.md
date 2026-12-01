# Checked ASCII and the tokenizer triangle

Import [`Silmaril.Formats.Ascii.Checked.Thms`](../../Silmaril/Formats/Ascii/Checked/Thms.lean)
for `Silmaril.Formats.Ascii.Checked.Char` and `Text`. ASCII includes all 128
codes, including NUL and DEL, following [RFC 20](https://www.rfc-editor.org/rfc/rfc20).
The existing `Formats.Ascii.language` describes exactly the byte image.

`Char.ofNat?` checks the natural number **before** constructing a Unicode
character or byte. `ofChar?` and `ofByte?` reject every code above 127.
`Char.toByte` therefore cannot truncate an admitted code. `Text.ofString?`,
`ofChars?` and `ofBytes?` reject non-ASCII anywhere in the input; their success
laws identify the original input exactly. In particular, `[0xC3, 0xA9]` is
valid UTF-8 for `é` but fails ASCII construction.

`Text` is a checked `String` view. `toList`/`ofList` exchange lists of checked
`Char` values and are mutual inverses. `toChars`/`ofChars?`,
`toString`/`ofString?`, and `toBytes`/`ofBytes?` roundtrip. The byte methods use
`List UInt8`, matching the tokenization framework; existing `Formats.Bytes`
values can use their `toList`/`ofList` boundary. The UTF-8 laws also cover core
`String.toUTF8` and `String.fromUTF8?`.

Import [`Silmaril.Formats.Tokenization.Ascii.Thms`](../../Silmaril/Formats/Tokenization/Ascii/Thms.lean)
for the ASCII adapter to `SimpleLispToken.tokenize`. `Token` checks every
Unicode token's spelling, including whitespace and atom payloads.
`ofUnicode?` checks a token list; `tokenize?` runs the existing Unicode scanner
on a checked ASCII `Text`, then checks its output. `tokenizeBytes?` first checks
the raw byte input. Every `Text` succeeds (`commutes`); every successful
execution has the following `Commutes` witness (`commutes_of_checked`):

```mermaid
flowchart LR
  A[Checked ASCII text] -->|toChars| U[Unicode characters]
  A -->|tokenize?| T[Checked ASCII tokens]
  T -->|map Token.unicode| UT[Unicode tokens]
  U -->|SimpleLispToken.tokenize| UT
  A -->|toBytes| B[Exact bytes]
  T -->|encodeList Token.encode| B
  U -->|Utf8.encode| B
```

The byte equalities retain the full spelling, including leading, interior and
trailing whitespace. `Token.utf8_encode` establishes per-token UTF-8 coherence;
`consumeList_commutes` gives exact literal consumption for any untouched suffix.
The adapter uses the existing `Tokenization.graph`, `lift` and literal consumer.

This is an adapter over the Unicode scanner, not an independent byte scanner.
The Unicode tokenizer is total and lossless on all characters, so the triangle
holds on all ASCII text. Agreement with the dotted S-expression **reader** still
requires the existing `Simple` fragment; this adapter adds no reader claim.
Packed 7-bit storage and measured performance comparisons are outside this API.

Check the headers, proof closures and boundary examples with the pinned toolchain:

```sh
lake build --wfail +Silmaril.Formats.Ascii.Checked.Examples \
  +Silmaril.Formats.Tokenization.Ascii.Examples
```

The standalone [carrier examples](../../Silmaril/Formats/Ascii/Checked/Examples.lean)
and [tokenizer examples](../../Silmaril/Formats/Tokenization/Ascii/Examples.lean)
use kernel reduction; no native decision procedure is required.
