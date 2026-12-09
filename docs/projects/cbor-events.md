# CBOR items and events

The CBOR library models [RFC 8949 §3](https://www.rfc-editor.org/rfc/rfc8949.html#section-3)
at the representation level. Choose the interface by the input and the policy you need.

| Interface | Input and result |
| --- | --- |
| [`Cbor.decode`](../../Silmaril/Formats/Cbor/Value/Defs.lean) | Whole bytes to one definite `Value`. Accepts non-shortest arguments. |
| [`Cbor.decodeEvents`](../../Silmaril/Formats/Cbor/Events/Defs.lean) | Whole bytes to one event list. Also handles indefinite arrays, maps and chunked strings. |
| [`Sax.Token.step`](../../Silmaril/Formats/Cbor/Sax/Token/Defs.lean) | One byte to a partial token, completed event or rejection. |
| [`Sax.machine`](../../Silmaril/Formats/Cbor/Sax/Defs.lean) | Incremental byte-to-event parser for definite items with shortest heads. |
| `Value.toEvents` | Flattens a tree already in memory. |
| [`Events.Definite.run`](../../Silmaril/Formats/Cbor/Events/Definite/Defs.lean) | An event chunk and a stack to the remaining stack or failure. Does no byte parsing. |
| `Events.Definite.ofEvents` | Batch inverse for one definite item. Validates before encoding and decoding through the existing codec. |

## Representation and policy

| Major type | Representation |
| --- | --- |
| 0, 1 | Unsigned argument `n` or negative integer `-1 - n`. |
| 2, 3 | Byte and text strings carry raw bytes. Text can be ill-formed UTF-8. |
| 4, 5 | Arrays count items. Maps count pairs and retain order, arbitrary keys and duplicates. Both have matching end events with the original count. |
| 6 | Tag number followed by exactly one item. No end event or tag-specific content check. |
| 7 | Simple values 0–23 and 32–255, including false, true, null and undefined. Floats retain width in bytes (2, 4 or 8) and raw bits, including NaN payloads and signed zero. |

The event bounds require arguments and lengths below 2⁶⁴ and float bits that fit
the width. The indefinite grammar in `ItemEv` retains string chunk boundaries and
uses a break (`ff`) for each indefinite end. A break cannot stand alone or replace a
map value. Definite ends occupy **zero bytes**, so decoding the bytes of an arbitrary
event list cannot detect a missing, extra or mismatched definite end.

`encodeEvents` writes shortest heads, retaining the stored float width, map order
and indefinite forms. For example, `18 00` and `00` both decode to `uint 0`,
which encodes as `00`. Shortest heads alone imply neither
[deterministic CBOR](../../Silmaril/Formats/Cbor/Deterministic/Defs.lean) nor
[DRISL](../../Silmaril/Formats/Cbor/Drisl/Defs.lean).

## Structural validation

Start at `Events.Definite.initial`. Pass each successful `run` result to the next
chunk. Only `some .done` accepts at EOF. An item slot remains open across a tag.
A container replaces it with a count of child slots and the expected end.
No allocation proportional to a declared count is required.

[Theorems](../../Silmaril/Formats/Cbor/Events/Definite/Thms.lean) prove chunk
composition including failure, consumption of one slot by any encodable tree,
and acceptance exactly of flattened encodable trees. Every accepted list satisfies
`ItemEv`. Reconstruction succeeds precisely for the encodable tree that flattens
to the input. The broader [event codec laws](../../Silmaril/Formats/Cbor/Events/Thms.lean)
cover re-decoding emitted bytes even for indefinite streams.

Build the laws and [checked examples](../../Silmaril/Formats/Cbor/Events/Definite/Examples.lean)
with `lake build --wfail +Silmaril.Formats.Cbor.Events.Definite.Examples`.

## Reading bytes incrementally

Use `Sax.machine.feed (.ok Sax.initial) bytes` for the first chunk. Pass the first
component of each result to the next feed and deliver its event list in order.
Call `machine.complete` once at EOF on the final status and any undelivered output.
`machine.runChunks` collects the same observation. `Sax.parse` projects a successful
whole-input run to `some events` and maps every failure to `none`.

For example, feeding `81 19 03` emits `beginArray (some 1)` and waits for the
last byte of a two-byte argument. Feeding `e8` emits `uint 1000` followed by
`endArray (some 1)`. EOF now succeeds. EOF after the first chunk would fail with
`unexpectedEof`. A reserved, indefinite or overlong head gives `invalidToken`.
Any byte after a complete root gives `trailingData`. Feed errors stop the machine.
Already delivered events remain observable, even when a later byte in the same
chunk fails. Consumers requiring atomic acceptance must defer effects until EOF.

The tokenizer uses `argWidth`, `readArg` and `aiWidth` from the existing codec and
compares each completed head to its preferred encoding. A string is emitted as
one event once its entire payload arrives. The parser advances the same structural
stack used by the validator and eagerly emits all newly due ends. Its state keeps
the stack and partial token only. The list-based batch helpers collect their outputs.
There is no resource cap, byte offset, recovery mode or CBOR sequence framing.

### Proved guarantees

- [`Token.read_iff`](../../Silmaril/Formats/Cbor/Sax/Token/Thms.lean) characterizes
  exactly one bounded token and its bytes. Tokens alone impose no nesting rules.
- [`Sax.feed_token` and `feed_spec`](../../Silmaril/Formats/Cbor/Sax/Thms.lean)
  give immediate delivery, the residual validation stack and exact byte accounting
  for the emitted prefix plus the incomplete token.
- `parse_events_iff` and `parse_iff` characterize complete success exactly by
  the bytes of valid definite events and, equivalently, by the bytes and events
  of an encodable tree. Both existing batch decoders agree on every success.
  Thus this SAX reader accepts exactly what `Value.encode` emits on encodable
  trees. The raw decoders have wider input domains.
- `run_incomplete` and `run_append_complete` specify EOF and trailing data.
  The [shared machine laws](../../Silmaril/Formats/Parser/Event/Incremental/Thms.lean)
  preserve the verdict and output under arbitrary chunking, keep delivered prefixes,
  and make feed errors persist across suffixes.

Build the [token](../../Silmaril/Formats/Cbor/Sax/Token/Examples.lean) and
[parser examples](../../Silmaril/Formats/Cbor/Sax/Examples.lean) with
`lake build --wfail +Silmaril.Formats.Cbor.Sax.Token.Examples +Silmaril.Formats.Cbor.Sax.Examples`.
These check concrete splits, bit patterns, nested ends and malformed inputs.
The laws above concern the Lean codec and machine. No runtime performance bound
or equivalence to an external implementation is asserted.
