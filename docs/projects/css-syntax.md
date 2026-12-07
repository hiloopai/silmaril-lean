# CSS Syntax Level 3

`Silmaril.Formats.Css` is an executable model of the structural syntax of CSS:
bytes are decoded to code points, tokenized, and parsed into component values,
declarations and rules, following the algorithms of CSS Syntax Module Level 3
step by step. It is a syntax layer only: it does not know any property, selector,
at-rule grammar or rendering behaviour.

## Authorities

| Key | Document | Pin |
| --- | --- | --- |
| `w3c-css-syntax-3-20261001` | CSS Syntax Module Level 3, W3C Candidate Recommendation Draft, 1 October 2026, <https://www.w3.org/TR/2026/CRD-css-syntax-3-20261001/> | SHA-256 `8dc3adcc2b4e8fd8fa73c0be85cec67f006874ab42010cdf4528af4aa83f2878` (published HTML, retrieved 2026-12-07) |
| `w3c-css-syntax-3-20211224` | CSS Syntax Module Level 3, W3C Candidate Recommendation Draft, 24 December 2021, <https://www.w3.org/TR/2021/CRD-css-syntax-3-20211224/>; cited only for the EOF diagnostics of §5.4.8 and §5.4.9 | SHA-256 `413b27acb4e16721d28b487456359ecbcecba472c4310bd2f6a4939ad393738b` (published HTML, retrieved 2026-12-07) |
| `whatwg-encoding-7d2e3e0` | WHATWG Encoding Standard, `encodings.json` label table and the UTF-8 decoder, <https://github.com/whatwg/encoding> | commit `7d2e3e08e11f57ba1b080390b490d53648c6f69c`; `encodings.json` SHA-256 `078212b3697f60b81225b6671bd9da2604497abff0aa8e96e4d46605c02ac9e7` |

Both are in [references.bib](../../references.bib). Section numbers in the Lean
sources and below refer to the pinned CSS snapshot. The Editor's Draft retrieved
on the same day has the same text for every algorithm cited here.

`Silmaril/Formats/Css/Decode/Labels/Defs.lean` is generated from the pinned
`encodings.json`:

```sh
python3 -I scripts/css/encoding_labels.py ENCODINGS_JSON --check
```

## Modules

| Module | Contents |
| --- | --- |
| `Silmaril.Formats.Css.Syntax.Defs` | `Token` (§4), `ComponentValue`, `Declaration`, `Rule`, `BlockItem`, `Stylesheet` (§5.2); `Validity` (context validity as a parameter); `Diagnostic` |
| `Silmaril.Formats.Css.Decode.Defs` | §3.2 encoding choice (`sniff`), the Encoding Standard UTF-8 decoder with replacement (`utf8`), §3.3 filtering (`filter`) |
| `Silmaril.Formats.Css.Tokenizer.Defs` | §4.3: one definition per tokenizer algorithm; `tokenize` with code point spans and diagnostics |
| `Silmaril.Formats.Css.Parser.Defs` | §5.3 token stream, §5.5 parser algorithms, §5.4 entry points over code points |
| `Silmaril.Formats.Css.Defs` | Byte adapters: `parse?` and one `…?` function per §5.4 entry point, all `Bytes → Option _` |
| `Silmaril.Formats.Css.Thms` | Partiality of the adapters, decoding facts, kernel-checked acceptance and rejection examples |
| `Silmaril.Formats.Css.Tests` | Executable positive and negative tests (`#guard`) |

## Byte adapters

Each adapter is a partial function on `List UInt8`. It is meant to enter a
generic bytes-to-AST parser interface as the graph relation
`fun bytes ast => adapter bytes = some ast`. The interface itself is not
defined here.

| Adapter | §5.4 entry point | `none` when |
| --- | --- | --- |
| `parse?` | 5.4.3 parse a stylesheet (bytes, §3.2 decoding) | the encoding is unsupported (`parse?_eq_none_iff`) |
| `parseStylesheetContents?` | 5.4.4 | never |
| `parseBlockContents?` | 5.4.5 (context: a qualified rule's block) | never |
| `parseRule?` | 5.4.6 | syntax error |
| `parseDeclaration?` | 5.4.7 | syntax error |
| `parseComponentValue?` | 5.4.8 | syntax error |
| `parseListOfComponentValues?` | 5.4.9 | never |
| `parseCommaSeparatedListOfComponentValues?` | 5.4.10 | never |

Only `parse?` takes a stylesheet's bytes. The other entry points take a CSS
string, which the adapters read as UTF-8 (BOM removed, ill-formed sequences
replaced). `parseStylesheetWithDiagnostics` returns the stylesheet together with
its parse errors. The entry points in `Silmaril.Formats.Css.Parser` work on code
points and take any `Validity`.

## Coverage

| Specification | Status |
| --- | --- |
| §3.2 input byte stream | UTF-8 BOM; `@charset "…";` byte-exact sniffing in the first 1024 bytes; UTF-16 labels read as UTF-8; unknown labels ignored; UTF-8 fallback. Unsupported: see below |
| §3.3 preprocessing | Complete (`Decode.filter`; surrogates cannot occur in Lean `Char`) |
| §4 token types | All 24 token types except the conceptual `<EOF-token>` (the end of the list) |
| §4.3.1–§4.3.15 tokenizer algorithms | All, including the unicode-range flag |
| §5.2 parsing results | All; rule and declaration validity is the `Validity` parameter |
| §5.3 token streams | Mark and restore as saving the remaining tokens |
| §5.4.3–§5.4.10 entry points | All |
| §5.5.1–§5.5.11 parser algorithms | All, with the deviation below |
| Parse errors | Every "This is a parse error" step of §4.3 and §5.5, plus EOF in a simple block or function (2021 CRD), with code point offsets (table below) |
| Original text of custom properties | The source of the value's first to last token (after `!important` removal and trimming), in filtered code points |

The pinned snapshot has thirteen parse-error steps in §4.3 and §5.5. Each one
maps to a `DiagnosticKind`:

| Step | Kind |
| --- | --- |
| §4.3.1 `\` that is not a valid escape | `invalidEscape` |
| §4.3.2 comment ends at EOF | `eofInComment` |
| §4.3.5 EOF in string; newline in string | `eofInString`; `newlineInString` |
| §4.3.6 EOF in url (twice: directly, and after trailing whitespace) | `eofInUrl` |
| §4.3.6 `"`, `'`, `(` or non-printable in url; invalid escape in url | `badUrl` |
| §4.3.7 EOF after `\` | `eofInEscape` |
| §5.5.3 EOF or stop token in a qualified rule; `}` in a qualified rule | `eofInQualifiedRule`, `stopInQualifiedRule`; `closeBraceInQualifiedRule` |
| §5.5.7 `}` in a non-nested list of component values | `closeBraceInValue` |

Two further diagnostics go beyond the snapshot; see the next section:

| Step | Kind |
| --- | --- |
| EOF inside a simple block (§5.5.9; a parse error in the 2021 CRD §5.4.8) | `eofInSimpleBlock` |
| EOF inside a function (§5.5.10; a parse error in the 2021 CRD §5.4.9) | `eofInFunction` |

Numbers are exact: `Numeric` stores the significand digits and a decimal
exponent, so `1.50` and `15e-1` have the same value and no rounding takes place.
The sign character is kept separately.

## Deviation from the snapshot

§5.5.5 "Consume a block's contents" returns `rules` at `<EOF-token>` and
`<}-token>` without appending the pending declaration list `decls`. Read
literally, the trailing declarations of every block are lost (`a { color: red }`
would have no declarations), which contradicts §5.5.3 (the first item of a
qualified rule's block may be a list of declarations). `consumeBlockContents` appends a nonempty `decls` before
returning. The test `parse? "a { color : red !important; margin:0 }"` exercises
it.

One diagnostic behaviour is added. In the pinned snapshot, §5.5.9 and §5.5.10
return a simple block or function at `<eof-token>` without a parse error. The
2021 Candidate Recommendation Draft
(<https://www.w3.org/TR/2021/CRD-css-syntax-3-20211224/>, §5.4.8 and §5.4.9)
made it one: "&lt;EOF-token&gt; This is a parse error." The parser reports it as
`eofInSimpleBlock` or `eofInFunction` at the offset of the opening token, once
for each unclosed level, so `f([` reports both. Parse results do not change.
Diagnostics from a declaration attempt that is abandoned (the mark and restore
of §5.5.5) are discarded together with the attempt, so a construct that is
reparsed as a rule is reported only once.

The other algorithms are implemented literally, including two consequences
worth knowing:

* §5.5.6 re-tokenizes a `unicode-range` declaration from the source of all the
  tokens of its value, including a trailing `!important`, and does not trim the
  result.
* §5.4.10 drops a final empty group: `a,` has one group.

## Not implemented

* **Encodings other than UTF-8.** A UTF-16 byte order mark, or an `@charset`
  label of any other Encoding Standard encoding (single-byte, multi-byte,
  `replacement`, `x-user-defined`), makes `parse?` return `none` with the
  reason `Decode.Unsupported`. A transport-layer label and an environment
  encoding (§3.2) are not inputs; their absence is assumed.
* **Grammar matching.** §5.4.1 and §5.4.2 (parse according to a CSS grammar)
  and the productions of §7 need property and rule grammars, which are outside
  this module.
* **The An+B microsyntax** (§6), **style rule and `@charset` rule semantics**
  (§8) and **serialization** (§9).
* **Context validity.** `Validity.generic` accepts every rule and declaration.
  The context passed to `Validity` is the innermost enclosing construct
  (stylesheet, at-rule name or qualified rule), not the full ancestry.
* **Proved fuel adequacy.** Loops are bounded by fuel derived from the input
  length; the bound is argued in the module documentation and its absence of
  effect (`DiagnosticKind.fuelExhausted`) is tested, including on deeply nested
  input, but not proved.
* **Conformance proofs.** The parser is a transcription of the algorithms, not
  proved against a declarative grammar. §4.1 and §5.1 railroad diagrams are
  informative and not modelled.
* **Location** of a stylesheet (§5.4.3) and the CSSOM.

## Checks

```sh
lake build --wfail +Silmaril.Formats.Css.Thms +Silmaril.Formats.Css.Tests
```

`Silmaril.Formats.Css.Tests` covers every token type, escapes and their
replacement cases, exact numbers, `url(` quoted and unquoted, bad strings and bad
URLs, comments, CDO/CDC, unicode ranges (only when allowed), nested rules and
nested declarations, statement and block at-rules, top-level `}` recovery, EOF in
every construct, invalid declarations, `{}`-blocks in property and custom
property values, the custom-property guard of §5.5.3, `!important`, every entry
point's success and syntax-error cases, a non-generic `Validity`, BOMs, `@charset`
labels, ill-formed UTF-8, preprocessing, every diagnostic kind, and nesting
depth up to 2000.
