# Absolute singular JSON reads

Import `Silmaril.Formats.JsonPathProfile.Thms` for the public API and laws.
`Rfc9535.lower` admits an absolute query of singleton name and index selectors.
`SQLite.lowerRead` admits an absolute single-path read with bare or quoted
labels, nonnegative indices and positive distances from the end. Both return
`Except` with a dialect-specific admission error or a `ReadPath`. The empty
path selects the root `$`. [Definitions](Defs.lean) · [Theorems](Thms.lean)

| RFC 9535 spelling | SQLite spelling | Decoded read step |
| --- | --- | --- |
| `$['a.b']` | `$."a.b"` | Member named `a.b` |
| `$['0']` | `$."0"` or `$.0` | Member named `0` |
| `$[0]` | `$[0]` | Array index zero |
| `$[-1]` | `$[#-1]` | Last array element |
| `$[-2]` | `$[#-2]` | Penultimate array element |
| — | `$[#]` | Append position, rejected by `lowerRead` |
| — | `$[#-0]` | Zero distance, rejected by `lowerRead` |

An end distance is positive and is measured against the array at that step.
`fromEnd_eq_ok_some_iff` characterizes the selected index by `index + distance
= length`. An excessive distance, a wrong container kind or a missing key
gives `.ok none`. `resolve_ofAbsolute` connects ordinary key/index reads to
`JsonWire.Path.resolve`, including its duplicate-key diagnostic. `shared_resolve`
proves that the two decoded dialect representations of a shared path lower to
the same lookup before projection. The shared bounds are the RFC's exact integer
range and scalar-Unicode member names without U+0000.

`resolve` retains present JSON null as `.ok (some (.scalar none))`. `resolveD`
accepts an admitted path and supplies a caller fallback only for `.ok none`.
The RFC query AST also represents multi-selector children, wildcard, slice,
filter and descendant segments. They report `.nonSingular` at admission,
even when the particular input would give zero or one result.

`SQLite.project` uses the existing `SqlValue` type for the single `json_extract`
path observation. Both absence and JSON null project to SQL NULL. Booleans
project to 0 or 1, and scalar-Unicode strings project to UTF-8 SQL TEXT,
including embedded NUL bytes. The decoded AST can identify non-Unicode strings
and rejects their projection. The number and container cases also report
explicit projection errors. For example `1` and `1e0` decode to the same
`JsonWire` decimal but produce INTEGER and REAL respectively in SQLite.
Container projection would require a separate contract for SQLite's JSON text
rendering and subtype. [Checked examples](Checks.lean)

## Scope and references

The adapter starts with decoded ASTs. A path parser would validate the root,
lexing, delimiters, escapes, integer spelling and full input consumption before
calling these functions. RFC dot shorthand and quoted name selectors carry
the same decoded name. SQLite retains bare and quoted label constructors. A
quoted label carries the decoded name. Delimiters and escape spellings belong
to the path text. The SQLite observations concern single-path reads of RFC 8259
documents with unique scalar-Unicode member names free of U+0000, using path
text that represents the decoded steps. Both the document and path are subject
to SQLite's size and depth limits. Exact decoded names compare without normalization.
Checked lookup reports a duplicate matching name. SQLite 3.54.1's lookup
selects the first matching label. The Lean laws concern the two AST
profiles. Multi-result execution, JSON5 and JSONB representation, path edits,
multi-path SQL calls, operator abbreviations and jq are outside the profile.

- RFC 9535, February 2024. Sections 2.1, 2.3.1, 2.3.3, 2.3.5.1 and 2.5 pin
  the integer interval, decoded name and index selectors, singular query
  grammar, and child and descendant segment distinction. The RFC Editor
  text has SHA-256 `bfcb53387d47e3b807bdb695d0a3e136f0c515947289d9c67df354f12ae1fda5`.
  [RFC 9535](https://www.rfc-editor.org/rfc/rfc9535.html)
- SQLite 3.54.1, Fossil check-in
  `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`,
  Git commit `57520227c95396ce39ba6ecaac8d475b78dd3964`. `jsonLookupStep`,
  `jsonLabelCompare`, `jsonReturnFromBlob` and `jsonExtractFunc` are in `src/json.c`.
  The vendored 3.54.1 amalgamation `sqlite3.c` has SHA-256
  `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
  [Source](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/json.c) ·
  [Amalgamation digests](../../../corpus/sqlite/upstream.sha256)
- SQLite 3.54.1 `json1.html` §§3.3 and 4.8 in `sqlite-doc-3540100.zip`
  (archive SHA-256 `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`).
  In SQLite, reads at `[#]` and `[#-0]` return SQL NULL. The profile rejects
  them at admission so these positions remain distinct from a valid read
  that finds no element. [Pinned documentation archive](https://sqlite.org/2026/sqlite-doc-3540100.zip)

```sh
lake build --wfail +Silmaril.Formats.JsonPathProfile.Checks
```
