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

## Incremental token and event production

[Machine](../../Silmaril/Formats/Parser/Event/Incremental/Defs.lean)
separates a one-symbol `step` from `finish`. Call `feed` with `.ok m.init`
and a chunk, consume its output and pass its returned state to the next
`feed`. A chunk can be empty. At the end of the frame, call `complete`
on the last result **before** consuming that result's output. It appends
any EOF output exactly once. Alternatively, after consuming every chunk's
output, call `complete (state, [])`. A caller chooses frame boundaries.
EOF may commit a pending token, close a record or report truncation.

The observation is a verdict paired with ordered output. Each step and
EOF can commit output even on failure. A feed error prevents further
steps and suppresses EOF. `parse?` returns only a successful whole output.
On failure it discards the error and prefix because committed output alone
cannot establish the validity of the complete frame. Consumers requiring
atomic delivery must withhold side effects until success.

[Incremental.Thms](../../Silmaril/Formats/Parser/Event/Incremental/Thms.lean)
proves prefix growth before EOF, sticky feed errors and chunk invariance
for the entire observation. The optional
[transducer adapter](../../Silmaril/Formats/Parser/Event/Incremental/Transducer.lean)
agrees with `Streams.Transducer.run` on state and output. Its `tokenize`
agrees with the output of `Machine.run` even on errors and loses the
terminal verdict. The generic machine imposes no memory or progress bound.
The reference runners collect lists and give no stack or throughput guarantee.
An error type can distinguish invalid, unsupported and exhausted inputs.
A machine alone provides none of the semantic evidence carried by a
[bounded parser family](../../Silmaril/Formats/Parser/Bounded/Defs.lean).

## Connecting stages

For a lexer `u` and token parser `d`, `u.pipe d` passes each committed
batch directly to `d`. A downstream error (`.inr`) on committed data takes
precedence over an upstream error (`.inl`) reported after that data.
Any tokens from upstream EOF are delivered before downstream EOF.
Downstream EOF runs only after both upstream and delivery succeed.

[Pipeline.Thms](../../Silmaril/Formats/Parser/Event/Pipeline/Thms.lean)
proves agreement with batch delivery at every input prefix (`pipe_feed`)
and after EOF (`pipe_run`), including the error tag and emitted prefix.
For complete success, `pipe_parse?` gives
`(u.pipe d).parse? xs = (u.parse? xs).bind d.parse?`. These statements
compare observations regardless of the number of upstream calls after downstream
failure. The incremental implementation stops as soon as either stage fails.

The [worked pipeline](../../Silmaril/Formats/Parser/Event/Pipeline/Examples.lean)
connects an [ASCII decimal lexer](../../Silmaril/Formats/Parser/Event/Incremental/Examples.lean)
to a three-state parser for one number with an optional final period.
Leading zeros are allowed. Signs, spaces and multiple records are excluded.
The parser emits the payload and a stop without constructing an AST.
A separate fold recovers the payload for any input lexed as a single
number. Closed checks exercise split digits, early delivery, both EOF
emissions and competing errors. This example makes no claim about a
standard wire grammar.

```sh
lake build --wfail +Silmaril.Formats.Parser.Event.Pipeline.Examples \
  +Silmaril.Formats.Parser.Event.Incremental.Transducer
```
