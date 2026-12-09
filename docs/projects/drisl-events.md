# Counted DRISL events

The [event API](../../Silmaril/Formats/Cbor/Drisl/Events/Defs.lean) works on
the existing [ordered syntax](../../Silmaril/Formats/Cbor/Drisl/Ast/Defs.lean).
Use `Number` for DRISL or `Int64` for ATProto core. A scalar retains the whole
number or link. Binary64 bits, unsigned and negative integer arguments
(`nint n` means `-1-n`), inline bytes, strings and links remain distinguishable.
The link type can be a validated `Cid profile` or a typed DASL link. No CID is
dereferenced. The [shallow DASL adapter](../atproto-dasl.md) forgets member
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

The [theorem header](../../Silmaril/Formats/Cbor/Drisl/Events/Thms.lean)
proves that reading succeeds exactly on the grammar, that every tree reads
back unchanged, and that every accepted sequence re-emits unchanged. These
laws require no equality tests or inverse assumptions on scalar payloads.
[Checked examples](../../Silmaril/Formats/Cbor/Drisl/Events/Examples.lean)
exercise nested syntax and malformed sequences.

```sh
lake build --wfail +Silmaril.Formats.Cbor.Drisl.Events.Examples
```

## Forward CBOR event translation

[`Drisl.Sax.step`](../../Silmaril/Formats/Cbor/Drisl/Sax/Defs.lean)
consumes one definite CBOR event at a time. `feed` handles chunks.
Start at `initial`, pass the returned state to the next chunk and accept only
`.done` at EOF. `translate` checks completion on a whole event list. A tag
opens a pending link. Only tag 42 followed by definite bytes starting with
zero can emit a link, and the CID codec must accept the remaining bytes.

Map keys must be UTF-8 text, strictly increasing by their entire encoded CBOR
keys. The adapter keeps the previous key of each open map and never sorts.
Counts and matching ends are checked. Text and byte strings arrive as complete
payloads. The state contains no completed subtrees. A successful prefix can
still be followed by an error. The CBOR producer is responsible for head
widths and argument bounds. In particular, `Cbor.decodeEvents` alone erases
overlong heads and cannot certify canonical input.

| Numeric codec | Accepted numbers |
| --- | --- |
| `drislCbor` | Both CBOR integer spaces and admitted binary64 bits |
| `i64Cbor` | Signed 64-bit integers only |
| `drislI64FloatsCbor` | Signed 64-bit integers and admitted binary64 bits |

Binary64 excludes infinities, NaNs and negative zero. Use `Cid.codec .dasl`
for exact DASL CIDs, `.bdasl` to also admit BLAKE3, or `emptyCid` to reject
all links. `Cid.codec .any` has a broader CIDv1 policy. These built-ins
exclude CID-prefix profiles. See the [profile definitions and sources](../../Silmaril/Formats/Cbor/Drisl/Defs.lean).
ATProto core excludes schema validation. No hash integrity check is implied.

The [forward laws](../../Silmaril/Formats/Cbor/Drisl/Sax/Thms.lean) prove
chunk composition and exact equality with the ordered interpreter on
`Value.toEvents`, including rejection of noncanonical maps. For encodable
values, this also equals emission after `parseCbor?` on the shortest
definite bytes. The proofs require only that the numeric codec rejects
tags, which holds for all three codecs above.
[Examples](../../Silmaril/Formats/Cbor/Drisl/Sax/Examples.lean)
check key ordering, profile differences and malformed inputs.

```sh
lake build --wfail +Silmaril.Formats.Cbor.Drisl.Sax.Examples
```
