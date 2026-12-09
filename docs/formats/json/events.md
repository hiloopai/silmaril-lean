# Structural JSON events

[JsonWire.events](../../../Silmaril/Formats/JsonWire/Ast/Defs.lean) flattens a tree.
A scalar emits one event. An array encloses its children between
`startArray` and `endArray`. An object encloses alternating keys and values
between `startObject` and `endObject`. Each value may itself be a container.
Member order and repeated names are significant.

[JsonWire.Sax](../../../Silmaril/Formats/JsonWire/Sax/Defs.lean) reads these
events into the same indexed tree. The number carrier is a parameter. With
the default `Decimal`, equality distinguishes the sign of zero and retains
the coefficient and exponent. Keys and strings keep every UTF-16 code unit,
including lone surrogates. Profile checks such as unique names are separate.
Events contain no commas, colons, whitespace, source spans or original spellings.

The [reader laws](../../../Silmaril/Formats/JsonWire/Sax/Thms.lean) characterize
all successes, with no hypothesis about the input.

* `readPrefix? es = some (v, rest)` iff `es = events v ++ rest`. Nothing
  constrains the suffix.
* `read? es = some v` iff `es = events v`. This proves both round trips
  and injectivity on trees. Truncation, mismatched closes, misplaced keys
  and multiple roots fail the complete read.

These functions operate on a tree or a list of semantic events. Neither
performs lexical analysis or consumes a live source.

[Checked examples](../../../Silmaril/Formats/JsonWire/Sax/Examples.lean)
cover nesting, repeated keys, signed zero and malformed streams.

```sh
lake build --wfail +Silmaril.Formats.JsonWire.Sax.Examples
```
