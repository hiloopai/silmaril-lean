# RFC 8259 JSON parser demo

`Silmaril.Formats.JsonDemo` reads a complete JSON text from `List UInt8`.
It uses Lean core and can be imported independently of the repository's other
format readers. The input and token carriers are concrete lists.

| Import | Entry points |
| --- | --- |
| `Silmaril.Formats.JsonDemo.Lexer.Defs` | `lex : List UInt8 → Except LexError Lexed` returns significant tokens. `scan : List UInt8 → Except LexError Scanned` also returns whitespace pieces. Both give zero-based source byte starts and record EOF, including trailing whitespace. |
| `Silmaril.Formats.JsonDemo.Lexer.Thms` | `lex_eq_scan_filter` proves that `lex` equals `scan` followed by `Scanned.significant`. |
| `Silmaril.Formats.JsonDemo.Defs` | `parseTokens : Lexed → Except SyntaxError Value` checks the grammar over caller-supplied tokens. `parse : List UInt8 → Except Error Value` runs both stages. |

```lean
import Silmaril.Formats.JsonDemo.Defs

open Silmaril.Formats.JsonDemo

#eval parse ("{\"ok\":[true,-0.25E+03]}".toUTF8.data.toList)
#eval parse ("true false".toUTF8.data.toList)
```

The first result is an object with one member, whose value is an array containing
a boolean and the number spelling `-0.25E+03`. The second result is
`.error (.syntax ⟨.trailingInput, 5⟩)`. Use a byte list directly to test malformed UTF-8.

## Accepted input and values

- A text contains one value with optional surrounding whitespace. Whitespace
  is ASCII space, tab, LF or CR. Any JSON value can appear at the top level.
  Arrays and objects admit empty contents. Object keys require double quotes,
  colons separate keys from values, and commas separate items or members.
  Trailing commas, comments and a leading UTF-8 BOM are errors.
- A number is `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?` with ASCII
  digits. `Value.number` stores the validated spelling as a `String`, so
  `-0`, `0` and `0e0` remain distinct. Parsing performs no numeric conversion,
  rounding or exponent expansion. Leading zeroes and incomplete fractions or
  exponents are errors.
- Strings and object keys decode to Lean `String` values. Raw bytes inside a
  string must encode Unicode scalar values in UTF-8, with no overlong encodings,
  surrogate encodings, values above U+10FFFF or incomplete byte sequences.
  Raw U+0000 through U+001F are errors. The lexer supports the simple JSON
  escapes and `\u` followed by four hex digits. A high surrogate must be
  followed immediately by a low-surrogate `\uXXXX` escape. The pair decodes
  to one scalar. Isolated, reversed and mismatched surrogates are errors, even
  though RFC 8259 §§7 and 8.2 allow lone surrogate escapes in the ABNF.
  Escaped controls and Unicode noncharacters that are scalar values are
  retained. U+FEFF inside a string is ordinary string content.
- Objects are ordered lists of pairs. Every member is preserved, including
  duplicates whose key spellings decode to the same string. The parser
  performs no Unicode normalization.

Tim Bray, *The JavaScript Object Notation (JSON) Data Interchange
Format*, December 2017, §§2–9. The RFC text has SHA-256
`61a5378f4255c720beb2a4b4a63b29540147c140f36988bf086291989b4cd2d7`.
[RFC 8259](https://www.rfc-editor.org/rfc/rfc8259.txt)

## Diagnostics and resource bounds

The lexer scans the entire input before grammar checking, so a lexical error
can precede an earlier grammar error. A string, number or literal must end at
EOF, JSON whitespace or one of the six structural punctuation bytes. A
violation reports `invalidTokenBoundary` at the first byte after the token.
An unrecognized byte at a token start reports `unexpectedByte`. In
particular, non-ASCII bytes outside strings are rejected by the ASCII token
rules. Malformed UTF-8 inside a string reports `invalidUtf8` at the start of
the sequence. Ill-formed hex digits report `invalidUnicodeEscape` at the
first bad digit or EOF. A surrogate pairing error reports `unpairedSurrogate`
at the first escape's backslash. Syntax errors point to the next token or to
`endOffset` at EOF. `trailingInput` points to the first token after a value.

The parser is total and pure. The lexer uses byte count plus one as fuel for
its outer loop and passes the remaining bound to string scanning. The grammar
uses twice the token count plus one, since entry into an array item can reach
the value parser without consuming another token. Public entry points compute
these budgets. There is no separate configured cap on nesting, string length
or number length. The demo materializes both tokens and the result tree.
Deeply nested input uses recursive calls, and practical limits depend on the
evaluator's stack, memory and reduction budget.

## Whitespace scanning and fusion

`scan` reads the original byte list and emits one piece for each whitespace
byte outside a lexeme and one piece for each significant token. Pieces are
in source order. On success, `Scanned.significant` filters out the whitespace
pieces and carries the EOF offset through. `lex` skips those bytes as it
scans, so it never builds the intermediate piece list. Both loops use the
same punctuation and scalar dispatch. String readers consume spaces inside
quotes, and scalar readers check their boundary against the original suffix.

`lexLoop_eq_scanLoop_filter` proves the loop equality by induction on fuel
for any starting cursor and any reverse piece accumulator, with the fused
accumulator initialized to the corresponding significant tokens.
`lex_eq_scan_filter` instantiates it for every byte list with empty
accumulators, byte offset zero and byte count plus one as fuel. Equality is
over the entire `Except` result, so it includes token payloads and starts in
order, EOF after trailing whitespace, and the kind and offset of any lexical
error, including fuel exhaustion.

Both outputs retain the validated number spelling. `scan` preserves the
individual whitespace bytes and their positions, while `lex` retains only
their effect on token starts and EOF. Both decode strings, so spellings such
as `"a"` and `"\u0061"` yield the same string payload. The piece list alone
cannot reconstruct the source bytes and carries no significant-token end
positions.

The generic list-byte token relation can describe admitted spellings for an
already specified token (or piece), and `lift` composes spellings for a
specified list. `Postfix` can express what remains after such a spelling.
The generic consumers are given expected tokens. JSON scanning starts at a
cursor and chooses the next token using dispatch and boundary checks. For
example, literal prefix consumption can consume `null` from `nullx` and
leave `x`, whereas the JSON scanner reports `invalidTokenBoundary` at byte
4. A spelling relation can describe recognized slices, but connecting it to
this scanner would require a separate account of selection, boundaries and
errors. [List-byte token denotation and consumption](tokenization.md)

## Checks and scope

From the repository root with the pinned Lean toolchain:

```sh
lake build --wfail +Silmaril.Formats.JsonDemo.Tests +Silmaril.Formats.JsonDemo.Lexer.Tests
make check CHECK_TARGETS='+Silmaril.Formats.JsonDemo.Tests +Silmaril.Formats.JsonDemo.Lexer.Tests'
```

`Tests.lean` checks closed examples by kernel reduction, and runs `#guard`
vectors over values, token offsets and error kinds. The vectors exercise
whitespace, complete input, malformed boundaries, number spelling, UTF-8 and
escapes, surrogate handling, duplicate keys, and wide and nested arrays.
`Lexer/Tests.lean` checks the piece stream and applies the fusion theorems to
examples with quoted spaces, escaped and raw tabs, malformed boundaries,
trailing whitespace and fuel exhaustion. The fusion proof compares the two
drivers using the same lexeme reader. Soundness and completeness against
RFC 8259, grammar equivalence and fuel adequacy are outside its scope.

## Integration points

- Replace the byte cursor behind `lex` with a cursor over `KBytes`. Keep
  bounded lookahead for UTF-8 and preserve source byte positions. Compare the
  resulting token values and errors on identical bytes with the list backend.
- Adapt the grammar's token input at `parseTokens` once the generic token API
  and `KTokens` are available. The grammar needs ordered significant tokens,
  token starts and an EOF location. The caller must supply lexer-validated
  number spellings and decoded strings. `parseTokens` checks token structure
  and trusts those payloads.
- Build token spans where the lexer knows both the start and the cursor after
  the token. A later CST or source-trivia layer can use that information.
  This demo only retains the start offset, decoded payload, and EOF offset.
