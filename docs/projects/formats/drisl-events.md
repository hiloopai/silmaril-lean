# Counted DRISL events

The [event API](../../../Silmaril/Formats/Cbor/Drisl/Events/Defs.lean) works on
the existing [ordered syntax](../../../Silmaril/Formats/Cbor/Drisl/Ast/Defs.lean).
Use `Number` for DRISL or `Int64` for ATProto core. A scalar retains the whole
number or link. Binary64 bits, unsigned and negative integer arguments
(`nint n` means `-1-n`), inline bytes, strings and links remain distinguishable.
The link type can be a validated `Cid profile` or a typed DASL link. No CID is
dereferenced. The [shallow DASL adapter](../../atproto-dasl.md) forgets member
order when it constructs a dictionary. That projection lies outside the
lossless syntax laws.

## Structural grammar

```text
value  = scalar | beginArray(n) valueⁿ endArray | beginMap(n) memberⁿ endMap
member = key(String) value
```

`emit` flattens an AST. `read?` folds a complete event list from right to left
to prepend ordered children. Neither reads bytes. Structural validity permits
duplicate and unsorted keys, and does not constrain the number or link carrier.
It requires one root, matching brackets and counts, and a value after every key.

The [theorem header](../../../Silmaril/Formats/Cbor/Drisl/Events/Thms.lean)
proves that reading succeeds exactly on the grammar, that every tree reads
back unchanged, and that every accepted sequence re-emits unchanged. These
laws require no equality tests or inverse assumptions on scalar payloads.
[Checked examples](../../../Silmaril/Formats/Cbor/Drisl/Events/Examples.lean)
exercise nested syntax and malformed sequences.

```sh
lake build --wfail +Silmaril.Formats.Cbor.Drisl.Events.Examples
```
