# Structural event streams

[Event.Defs](../../Silmaril/Formats/Parser/Event/Defs.lean) packages
`emit : A → List E` and `decode : List E → Option A` as `Codec E A`.
Emission traverses an existing AST. Decoding consumes a whole structural
event list. A format that uses a prefix reader must check the remainder.
Byte decoding, lexical tokenization, incremental parsing and source spelling
are separate concerns. There are no format-specific imports.

Choose a supported AST predicate `P` and an independent structural grammar
`W` on event lists. The following obligations can be proved separately.

| Law | Obligation |
| --- | --- |
| `RoundTrips P` | Decoding the emission of any supported AST recovers that AST. |
| `Sound P` | Every successful fold returns a supported AST. |
| `Recognizes W` | The decoder succeeds exactly on the well-formed lists. |
| `Strict` | Re-emitting any successful result reproduces the input list. |

[Event.Thms](../../Silmaril/Formats/Parser/Event/Thms.lean) proves under
`RoundTrips` that emission is injective on `P` and that the graph of decoding
on `Canonical P` is the inverse graph. Canonical means *in the emitter's
image on P*. With `Sound`, normalization preserves the decoded AST, is
idempotent on success and fixes exactly the canonical lists. Then `Strict`
is equivalent to every accepted list being canonical. These laws impose no
byte canonicalization policy.

The [checked example](../../Silmaril/Formats/Parser/Event/Examples.lean)
supports one present natural-number payload. An explicit end marker is
canonical. EOF immediately after the payload is also accepted. The example
proves round trips and soundness for the full profile and exhibits the
noncanonical spelling for every payload. Closed checks cover empty input
and trailing data.

```sh
lake build --wfail +Silmaril.Formats.Parser.Event.Examples
```
