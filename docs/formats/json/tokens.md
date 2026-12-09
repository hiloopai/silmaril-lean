# RFC 8259 lexical tokens

[JsonWire.Tokens](../../../Silmaril/Formats/JsonWire/Tokens/Defs.lean) exposes
the two stages of the existing [wire reader](../../../Silmaril/Formats/JsonWire/Defs.lean).
Its tokens include all six punctuation marks. Names and string values use
the same string token. Only the surrounding grammar distinguishes them.

* `lex? bytes` requires valid UTF-8, skips RFC whitespace and decodes
  strings and finite decimals. A BOM, illegal escape or malformed exponent
  fails here. Empty input produces an empty token list.
* `parsePrefix? ts` parses one ordered value and leaves the remaining tokens
  untouched. `parse? ts` requires exactly one value. A trailing comma,
  missing colon or unmatched close fails structurally.
* `print tree` supplies punctuation and decoded payloads. Use the CST for
  original lexemes and whitespace. Neither token reader requires distinct
  member names or scalar-Unicode strings.

The shared lexer token type also has JSON5 identifiers and nonfinite
numbers. The RFC reader rejects these in the consumed prefix, including
synthetic identifiers spelling `true`, `false` or `null`. Comments and
JSON5 syntax are outside this interface.

The [proofs](../../../Silmaril/Formats/JsonWire/Tokens/Thms.lean) show
`parsePrefix? ts = some (tree, rest)` iff `ts = print tree ++ rest`.
For complete reads the suffix is empty. On **every** byte string,
`(lex? bytes).bind parse?` equals `JsonWire.parse? bytes`, including failure.
The suffix law concerns tokens. Calling `lex?` on a byte string still
requires the entire input to be lexically valid.

Check the laws and [examples](../../../Silmaril/Formats/JsonWire/Tokens/Examples.lean)
with `lake build --wfail +Silmaril.Formats.JsonWire.Tokens.Examples`.
See [RFC 8259 §§2–8](https://www.rfc-editor.org/rfc/rfc8259#section-2).
