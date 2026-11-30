# Experimental admissible histories for typed Redis handlers

The model takes a finite list of completed calls on one logical Redis database.
Every call has a unique occurrence ID, a client, a typed command, and invocation
and return positions. Positions are distinct event ordinals, with each call's
invocation before its return. The history supplies a concrete reply at each
occurrence ID. Replies at other IDs have no effect.

A serial explanation uses every call exactly once and keeps invocation order
within each client, including pipelined commands. The enumeration of input
calls is arbitrary. Calls from different clients can be reordered freely in
this sequential-consistency model.

## Projection and checked properties

1. `Trace.scSchedule?` checks the history and decodes each choice as a
   zero-based index into the remaining calls. Removing a selected call preserves
   the enumeration of the remainder. A choice is enabled when no remaining call
   precedes it on the same client. The decoder consumes both lists exactly.
2. `replay` builds the identified log in that order and uses the concrete reply
   recorded at each ID. The relational server machine must admit that sequence
   from the given initial store to the claimed final typed store. Handler
   choices are existential and subject to the existing handler relation.
3. `project` applies `QueryRel.observe` to keep the serial call/return trace
   together with the entire ending store. The State convention uses connection
   `id` and sequence number zero for each occurrence in the core trace.
   Those IDs identify the original calls and their clients. The projection
   checks client order before encoding the trace.

| Theorem | Checked property |
| --- | --- |
| `replay_sound`, `replay_complete` | A decoded trace yields an admissible log. Every admissible log and final store are obtained from some choice list with the same IDs, operations and concrete replies. |
| `project_iff` | Taking the direct image to core traces and ending stores gives exactly the serial traces of admissible logs, with the same ending store on both sides. |
| `serialTrace_legal` | The projected core trace satisfies the linearization sentence of the serial machine specification with its final store fixed. |
| `legacy_iff` | At the embedded deterministic Redis core inputs, the typed foundation/list history adapter admits exactly the embedded old `Redis.sc` outcomes that match the recorded replies. The embedding preserves the entire log and final store. |

The named composition uses the foundation, nonblocking lists, hashes, counted
hashes and sets already on main. The theorems are parametric in the request and
response types of a relational handler over `Data.Store`. Packed bitfields have
a separate response type and can use the generic history interface with their
own handler. [Sequential composition (#6056)](https://github.com/hiloopai/silmaril-lean/pull/6056)

## Checked two-client example

Client 0 pipelines `HSET` and `HGETALL` on the same key. Client 1 issues
`LLEN` on that key. The valid choice list `[1, 1, 0]` runs `HSET`, `LLEN`,
and `HGETALL` from the empty store. `LLEN` records a wrong-type error and
`HGETALL` admits either of two distinct field/value orders as concrete array
replies. Both runs end in the same typed hash store. Choosing the read ahead
of the write violates client order. Choosing `LLEN` first respects client
order, but cannot explain the recorded wrong-type error. The decoder also
rejects truncated or surplus choice lists. [Lean checks](../../../../Silmaril/Servers/Redis/Data/AdmissibleHistory/Checks.lean)

The model covers closed, completed histories and abstract choices for already
typed requests. Pending operations, wall-clock or real-time guarantees, sockets
and wire parsing, replication, and probabilities are outside the model.
[Evidence shard](admissible-histories.toml)
