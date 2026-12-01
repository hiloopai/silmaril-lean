# CAS email profiles

Import `Silmaril.Formats.Email.Dasl.Thms`. The semantic input is the existing email
`Schema.Message String Int64 String Unit`. A raw-only object can carry any original
.eml file, including a message outside this text profile. [Schemas](../Schema/Defs.lean) · [Types and relations](Defs.lean) · [Codecs](Codec.lean)

## Node grammar

Square brackets denote ordered DASL lists with exactly the displayed fields.
`list(T)` permits any number of entries. `opt(T)` is either `[]` or `[T]`.
All fields are inline except the raw link.

| Form | DASL node |
| --- | --- |
| Bare | A single blob link to a raw CID |
| Parsed | `["silmaril/email/v1", bodyPolicy, metadata]` |
| Parsed with original | `["silmaril/email+raw/v1", parsed, bare]` |
| Body policy | `"preserve"` or `"lf"` |
| Core metadata | `["core", core]` |
| Structured metadata | `["structured", core, opt(headers)]` |
| Core | `[list(author), date, body]` |
| Headers | `[list(to), list(cc), opt(list(bcc)), opt(sender), list(replyTo), opt(subject), opt(messageId)]` |

Addresses, subjects, message IDs and bodies are Lean strings (UTF-8 text on the
wire). Lists preserve order and duplicates. Missing headers and present empty
headers have distinct encodings. Bcc alone distinguishes absence (`[]`), present
empty (`[[]]`), and present with recipients. The extension is `Unit` and takes
zero slots. Dates are integral POSIX seconds in UTC, from −2⁶³ through 2⁶³−1.
The input adapter owns syntax, date conversion, address interpretation and MIME
decoding. The core projection retains only the authors, date and body. The
structured projection retains all header fields modeled by this instantiation.

Both policies start with the adapter's decoded body. `preserve` retains its text.
`lf` replaces each CRLF with LF and then each remaining CR with LF. Address and
header strings pass through unchanged. These rules never modify the bytes used
for the raw CID. Schema decoding checks node kinds, exact arities, version and
policy tags, option shapes and link codecs. The bounded canonical DASL writer
checks the underlying CBOR size bounds (including array and UTF-8 byte lengths
below 2⁶⁴). The reader also checks canonical CBOR, UTF-8 and signed integer bounds.
`Parsed.FaithfulTo` checks the stored policy and fields against an interpretation
of the source. A successfully decoded node alone carries a claim about that source.

## CID and fidelity contracts

- `RawCid.ofBytes original` computes binary CIDv1 `01 55 12 20 || SHA-256(original)`.
  The digest input is the entire original byte sequence in a single raw block,
  including line endings, folding and non-text octets. The bare link serializes
  as CBOR tag 42 containing a byte string with a leading zero and that binary CID.
  [CID profile](../../Cbor/Drisl/Cid/Defs.lean) · [DASL wire](../../Dasl/Wire/Defs.lean)
- `Object.cid?` hashes the emitted canonical CBOR block with the object codec,
  yielding `01 71 12 20 || SHA-256(block)`. This applies even when the whole node
  is a bare link. `RawCid` and `NodeCid` refine the repository's DASL CID type.
  `Object.raw?` and `Object.parsed?` expose the available observations to clients.
  The checked operations enforce the SHA-256 input length bound of fewer than
  2⁶¹ octets. [SHA-256](../../../Crypto/SHA256.lean) · [Public laws](Thms.lean)
- `RawCid.Integrity key bytes` checks the input bound and recomputes the CID.
  `key.resolve? read` verifies a typed raw lookup. `Object.ExactSource read original`
  requires resolution to those exact original octets. Its uniqueness theorem is
  relative to this reader. No collision-resistance or digest injectivity premise
  enters the API.
- `Parsed.FaithfulTo parses source` requires a semantic message related to
  those bytes whose projection under the stored detail level and body policy
  equals the entire stored view. A wire adapter supplies `parses`.
  `WithRaw.Faithful` requires both exact resolution and semantic agreement for
  the same source. Parsed-only objects support comparison with supplied bytes.
  They provide no source lookup.

## Checked example

The report has an empty Bcc, the subject “Weekly note” and a two-line body.
Its 83-byte original includes CRLF. Its raw SHA-256 is
`efd91534f16ecd3ddf1237d82aee52de98594cc6be7f825c4e07a4a15603c9d9`.
The 41-byte bare-link block has SHA-256
`888faeb1a07a8bf428ecb31dcb187c30efbfcd4e9a9d74a211a67e3c83eed6a5`.
Changing CRLF to LF or folding the subject changes the raw CID. The folded subject
preserves the fixture's semantic interpretation. The examples pin the bare, parsed and paired CBOR encodings and
check recovery through the public decoder. Negative cases cover an incorrect
body, a reader returning the folded source under the original key, malformed
layouts, and an out-of-range date. [Examples](Examples.lean)

```sh
lake build --wfail +Silmaril.Formats.Email.Dasl.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.Dasl.Thms +Silmaril.Formats.Email.Dasl.Audits'
```
