# JSON as DASL values

`Silmaril.Formats.Dasl.Json.Defs` defines the scalar profile and typed path
semantics over `Dasl.Value`. `Thms` exposes their equations and number-spelling
round trip. These imports work independently of any source, page or index.

| JSON input | DASL value |
| --- | --- |
| null, Boolean, scalar-Unicode string | Corresponding DASL scalar |
| signed 64-bit integer in canonical decimal spelling | `i64` with the signed bit pattern |
| any other valid number token | `bytes` containing the exact UTF-8 token |
| array | DASL list in source order |
| object | DASL dictionary keyed by decoded scalar-Unicode strings |

For example, `0`, `-0`, `1.0` and `1E+003` preserve their distinct spellings.
`numberLexeme?` is a projection for values in the numeric image of this
profile. JSON has no byte-string type, so a byte string carrying a number
cannot collide with a JSON string or container.

The object policy requires unique decoded keys. Object member order is
intentionally immaterial to DASL equality. A literal key `a` and `\u0061`
name the same member. An unpaired UTF-16 surrogate escape in a key or string
is rejected by the token checker. Valid surrogate pairs and their literal
UTF-8 spelling denote the same scalar string. String escape spelling and
whitespace belong to the source, while number spelling is part of this
profile's value. Paths use `JsonPath` with string keys and zero-based natural
indices. `some .null` denotes a present null. `none` denotes absence, including
an incompatible step or out-of-range index.

## Producer contract

Supply original UTF-8 RFC 8259 bytes for a JSON document or one complete JSON
value per NDJSON line. Preserve delimiters, whitespace, and exact number tokens.
A producer that precomputes layout can propose zero-based half-open byte spans
in source order. A source-bound import must independently check byte coverage,
token meaning, grammar, unique decoded keys and agreement with the indexed
view. The scalar and path API has no file-binding theorem on its own. Existing
JSON wire, dialect and multipart commands keep their existing contracts.

## Source model and physical index

`Silmaril.Formats.Dasl.Json.Source.Thms` exposes the source relation. A JSON
proof covers one value and its leading and trailing whitespace. An NDJSON
proof covers zero rows for the empty file, or a nonempty sequence of values
separated by LF or CRLF. A final line break is optional. Blank lines are
rejected. Space and tab are the whitespace within a line. NDJSON projects to
one DASL list in file order.

`Index.Thms` provides separate sequence joins and object routing. A sequence
join uses its children's widths to select one child. An object index routes
in strict decoded string order to source member positions. The checked key
agreement and equal cardinality prove that every source position is selected
by its key and that decoded keys are unique. A path proof can use the
routing equations without constructing the dictionary's finite key set.

The source judgment checks tokens with the RFC 8259 lexer. Its constructors
join adjacent ranges and account for punctuation and framing. A checked
comparison of packed bytes implies equality with the corresponding byte
list slice. `Source.Document` includes a well-formed byte tree and covers its
entire extent. It expresses the DASL profile's compositional source grammar.
