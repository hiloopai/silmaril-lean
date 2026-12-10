# CBOR items and events

The CBOR library models [RFC 8949 §3](https://www.rfc-editor.org/rfc/rfc8949.html#section-3)
at the representation level. Choose the interface by the input and the policy you need.

| Interface | Input and result |
| --- | --- |
| [`Cbor.decode`](../../../Silmaril/Formats/Cbor/Value/Defs.lean) | Whole bytes to one definite `Value`. Accepts non-shortest arguments. |
| [`Cbor.decodeEvents`](../../../Silmaril/Formats/Cbor/Events/Defs.lean) | Whole bytes to one event list. Also handles indefinite arrays, maps and chunked strings. |
| `Value.toEvents` | Flattens a tree already in memory. |
| [`Events.Definite.run`](../../../Silmaril/Formats/Cbor/Events/Definite/Defs.lean) | An event chunk and a stack to the remaining stack or failure. Does no byte parsing. |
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
[deterministic CBOR](../../../Silmaril/Formats/Cbor/Deterministic/Defs.lean) nor
[DRISL](../../../Silmaril/Formats/Cbor/Drisl/Defs.lean).

## Structural validation

Start at `Events.Definite.initial`. Pass each successful `run` result to the next
chunk. Only `some .done` accepts at EOF. An item slot remains open across a tag.
A container replaces it with a count of child slots and the expected end.
No allocation proportional to a declared count is required.

[Theorems](../../../Silmaril/Formats/Cbor/Events/Definite/Thms.lean) prove chunk
composition including failure, consumption of one slot by any encodable tree,
and acceptance exactly of flattened encodable trees. Every accepted list satisfies
`ItemEv`. Reconstruction succeeds precisely for the encodable tree that flattens
to the input. The broader [event codec laws](../../../Silmaril/Formats/Cbor/Events/Thms.lean)
cover re-decoding emitted bytes even for indefinite streams.

Build the laws and [checked examples](../../../Silmaril/Formats/Cbor/Events/Definite/Examples.lean)
with `lake build --wfail +Silmaril.Formats.Cbor.Events.Definite.Examples`.
