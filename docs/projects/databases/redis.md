# Redis command semantics

This model describes one logical database on a single server with atomic
commands and no expiry or other background changes. A store is a partial map
`Key → Option Value`. Keys, string values and list elements are finite octet
sequences, including empty strings, NULs and arbitrary non-UTF-8 bytes. A stored
list has a head and a possibly empty tail. The function-space model admits
arbitrary initial maps. Starting from the empty map, each finite trace touches
only finitely many keys.

| Byte arguments | Reply and effect |
| --- | --- |
| `GET key` | Null for an absent key, a bulk string for a string, or `WRONGTYPE` for a list. |
| `SET key value` | OK. Overwrites the key with a string, including when it held a list. |
| `DEL key [key ...]` | Integer count of removed keys. Missing and repeated keys add zero after the first removal. |
| `LPUSH key element [element ...]` | Integer length. Pushes elements left to right, making the last argument the new head. Creates a list at an absent key and gives `WRONGTYPE` for a string. |
| `LPOP key` | Null for an absent key, the leftmost element for a list, or `WRONGTYPE` for a string. Popping the last element removes the key. |

`step` returns an abstract reply and next store. `atomic` is its graph in
the server library's `State.Atomic` relation. `error_preserves_store` proves
store preservation for every execution error. Replies are abstract, with a
single null value, and have no wire encoder in this slice.
[GET](https://redis.io/docs/latest/commands/get/) ·
[SET](https://redis.io/docs/latest/commands/set/) ·
[DEL](https://redis.io/docs/latest/commands/del/) ·
[LPUSH](https://redis.io/docs/latest/commands/lpush/) ·
[LPOP](https://redis.io/docs/latest/commands/lpop/)

## Traces and outcome relations

`sequential` maps an initial store and a command sequence to the singleton
observation from executing that sequence. Each log entry carries the command,
its positional identity and its reply. The log and ending store form the
observation. `run_legal` connects the executable fold to `State.Legal`,
`run_occurrences` recovers the original schedule from the log, and
`run_append` composes runs by threading the store and concatenating the logs.
[Definitions](../../../Silmaril/Servers/Redis/Defs.lean) ·
[Theorems](../../../Silmaril/Servers/Redis/Thms.lean) ·
[Server state vocabulary](../../../Silmaril/Servers/State/Defs.lean)

`concurrent` takes a finite, completed history whose entries have a unique
occurrence ID, a client ID, a command, and invocation and response positions in a
common event order. A schedule is a permutation of those entries. It must put
each command with a response before another command's invocation ahead of that
other command, and it must preserve invocation order within each client,
including pipelined calls. The history supplies event positions and the model
produces the reply values. `concurrent_occurrences` proves that the log
contains exactly the input occurrence IDs and commands, up to permutation.
A recorded reply can be compared with the reply for the same ID in the
observation. Pending or disconnected calls, stream delivery order and
equivalence to the server library's event-monitor definition are outside this
slice.

For example, start from an empty database. Client A invokes `SET k v` at event
0 and receives its response at 2. Client B invokes `DEL k` at 1 and receives its
response at 3. Both schedules below are checked, together with the exclusion
of the reversed schedule when the calls are nonoverlapping or share a client.

| Atomic order | SET reply | DEL reply | Ending store at `k` |
| --- | --- | --- | --- |
| SET, DEL | OK | 1 | Absent |
| DEL, SET | OK | 0 | `v` |

`Outcomes Input Result` reuses `QueryRel Store Input Result`, the curried
membership predicate for `(Store × Input) → Set Result`. `endings` takes the
direct image under the final-store projection, giving
`(Store × List Command) → Set Store` for sequential execution and
`(Store × History) → Set Store` for concurrent execution. The complete lattice
orders relations by pointwise inclusion. Meet is intersection, join is union,
bottom allows no outcomes, and top allows every outcome at each input.
Projection to ending stores is monotone.

A feature set selects command names. Both fragment operators are monotone in
that set, using empty outcome sets on disallowed inputs. `stringKV` selects
GET, SET and DEL. `lists` selects LPUSH and LPOP. Intersecting sequential
features gives the pointwise meet. The relational join permits outcomes from
either fragment at each input. Closing the union of features under execution
also admits mixed sequences, such as SET followed by LPUSH on a different key.
The checks witness strict inclusion for this pair of fragments.

The abstract KV interface has binary-valued read, overwrite and single-key
remove. With a string-only initial store, map these operations to GET, plain
SET and single-key DEL. The step and schedule correspondence theorems preserve
the replies under encoding, ending stores under embedding, and occurrence IDs.
Redis's multi-key DEL is in `stringKV`; its atomic multi-key effect is outside
the single-key correspondence.
[KV theorems](../../../Silmaril/Servers/Redis/Kv/Thms.lean) ·
[Checked examples](../../../Silmaril/Servers/Redis/Checks.lean)

## Scheduling trace VM

`Trace.run` accepts a completed history and a list of zero-based indices.
Each index selects a request from the remaining history in its original
enumeration. The VM removes that request and checks that no remaining request
must precede it by client order or real time. Validation requires unique
occurrence IDs, unique event positions and invocation before response.
Every successful trace consumes exactly one choice per request. An invalid
history, blocked or out-of-bounds choice, or a missing or extra choice
returns `none`.

The VM executes the decoded schedule with the core runner for all five
commands. It returns the ordered command and reply log with occurrence IDs,
and the ending store as an executable byte-key lookup function. A concrete
initial store can be supplied using `Store.empty` and `Store.write`. The
theorems quantify over every core initial store and completed history.
`Trace.run_sound` gives a core concurrent observation for every accepted
trace, and `Trace.run_choice_count` proves it has one choice per request.
`Trace.run_complete` follows the observation's linearization witness,
finding each successive occurrence in the remaining history to produce a
trace for the same log and entire ending store.
[VM definitions](../../../Silmaril/Servers/Redis/Trace/Defs.lean) ·
[VM theorems](../../../Silmaril/Servers/Redis/Trace/Thms.lean)

The demo runs all five commands on a shared binary key across three clients.
Its two valid traces change both replies and the ending lookup at that key.
It also checks rejection for both precedence constraints, malformed histories
and invalid trace lengths or indices.
[Runnable demo](../../../tools/redis-trace/Demo.lean)

## Command grammar and framing

`Syntax.parse` reads a list of byte arguments. It folds ASCII case in the first
argument and applies the productions in the table. It reports a missing
command, unsupported command name or an arity error for this grammar. For every
input and AST, `Syntax.parse_iff` proves that parsing returns that AST exactly
when `Syntax.Parses` relates it to the input.
[Syntax](../../../Silmaril/Servers/Redis/Syntax/Defs.lean) ·
[Agreement theorem](../../../Silmaril/Servers/Redis/Syntax/Thms.lean)

`Resp.parseFrame?` consumes a prefix with a positive `*<count>\r\n` array header
and that many `$<length>\r\n<payload>\r\n` arguments. It returns the unconsumed
suffix. Length counts octets, so payloads may include CRLF and zero bytes.
Lengths are canonical unsigned decimal and an argument may have length zero.
`Resp.parseRequest` requires one complete frame and distinguishes malformed
framing, trailing input and command errors. The examples check binary payloads,
empty arguments, malformed lengths and execution of a parsed command. The
wire layer covers this array-of-bulk-strings request subset, with no inline
protocol, null arguments, streaming decoder, connection handling, response
encoding or Redis resource limits.
[Framing definitions](../../../Silmaril/Servers/Redis/Resp/Defs.lean) ·
[Redis protocol specification](https://redis.io/docs/latest/develop/reference/protocol-spec/)

## Atomic script effects

The experimental C1 EVAL fragment runs decoded calls to the five core handlers
as one outer action, including protected errors and early return.
[Model and pinned probes](../redis-c1/experimental/atomic-script.md)

## Checking and extension

Run from the repository root with the pinned Lean toolchain and Lake dependencies.

```sh
lake build --wfail +Silmaril.Servers.Redis.Checks +Silmaril.Servers.Redis.Trace.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tools/redis-trace/Demo.lean
```

The model can grow by adding typed values, command productions and atomic cases.
Counted LPOP and further collection commands can build on this store and trace
interface. A later wire development can prove framing soundness and completeness
against a separate grammar, add response encoding and connect histories to
the server event monitor. Expiry, eviction, transactions, general Lua scripting,
blocking, authorization, multiple databases, clusters, persistence and
replication are outside the profile. Conformance of the Redis implementation is open.
