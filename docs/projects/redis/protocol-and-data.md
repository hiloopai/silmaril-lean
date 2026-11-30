# Protocol layers, typed data model, and replies

This document specifies the front-end parsing boundary (**RESP byte framing vs argv grammar vs typed AST**) and the core **typed data model and reply algebra** for the Redis formalization. All Redis-specific Lean shapes below are **Proposed interfaces**; existing repository precedents are linked explicitly.

## 1. Three-layer parsing boundary: RESP framing vs argv grammar vs AST

A Redis request travels from a TCP octet stream to a typed command through three distinct stages. Conflating them makes protocol errors indistinguishable from command errors, leaks wire-format quirks (RESP2 vs RESP3, inline telnet commands) into store semantics, and complicates round-trip proofs.

| Layer | Input → Output (Proposed) | What it decides | Errors produced | Existing repo precedent |
| --- | --- | --- | --- | --- |
| **1. Wire framing** | `ByteArray` (or chunk stream) → `Incomplete \| Malformed \| Frame (respVal, rest)` | CRLF framing, leading type byte (`*`, `$`, `+`, `-`, `:`, RESP3 tags), declared byte/array lengths, inline line splitting | Incomplete prefix (wait for more bytes) vs protocol framing error (`ProtocolError`) | [`Silmaril.Parse.ByteParse`](../../../Silmaril/Parse/ByteParse/Defs.lean), [`Silmaril.Servers.Tcp`](../../../Silmaril/Servers/Tcp/Defs.lean), [`Silmaril.Semantics.Tokens`](../../../Silmaril/Semantics/Tokens/Defs.lean) |
| **2. Argv grammar** | `argv : List ByteArray` → `Except CmdParseError Cmd` | Case-insensitive command/subcommand dispatch, arity checks, positional keys/values, keyword options/flags, mutual-exclusion rules, numeric argument syntax | Redis command-level syntax/arity errors (`-ERR unknown command`, `-ERR wrong number of arguments`, `-ERR syntax error`, `-ERR value is not an integer or out of range`) | [`Silmaril.Cli.Args`](../../../Silmaril/Cli/Args/Defs.lean) (grammar-as-data discipline, adapted to Redis keyword syntax) |
| **3. Typed command AST** | `Cmd` (inductive Lean term) | Well-formed, validated command intent consumed by the store transition relation | None at parse time; runtime errors (`-WRONGTYPE`, integer overflow, `EXECABORT`) belong to Layer 3/4 execution | Language ASTs in [`Silmaril.Net.Http`](../http.md) and [`Silmaril.Cli`](../cli.md) |

### Layer 1: RESP byte framing (multibulk and inline)

According to the first-party [Redis RESP specification](https://redis.io/docs/latest/develop/reference/protocol-spec/) and pinned Redis `8.12.0` (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, `src/networking.c:3250` `processInlineBuffer` and `src/networking.c:3398` `processMultibulkBuffer`):

- **Standard client requests (multibulk):** Clients send commands as a RESP **Array of Bulk Strings** (`*<argc>\r\n$<len₁>\r\n<bytes₁>\r\n…`). Bulk strings are binary-safe (arbitrary octets, including `\0`, `\r`, `\n`), length-prefixed in ASCII decimal, and terminated by `\r\n` (CRLF, bytes `0x0d 0x0a`).
- **Inline commands:** When the first byte of a request is **not** `*`, Redis dispatches to `processInlineBuffer`, reading a `\n`-terminated line and splitting space-separated (and quoted) tokens into `argv` (up to `PROTO_INLINE_MAX_SIZE`). Empty lines are skipped. Inline framing is a **wire-layer variant** that produces the same `argv : List ByteArray` type as multibulk framing—so command semantics never sees whether `PING` arrived as `PING\r\n` or `*1\r\n$4\r\nPING\r\n`.
- **RESP2 vs RESP3 wire types:**
  - **RESP2:** Simple strings (`+`), Simple errors (`-`), Integers (`:`), Bulk strings (`$`), Null bulk string (`$-1\r\n`), Arrays (`*`), Null array (`*-1\r\n`).
  - **RESP3 (superset):** Adds Null (`_\r\n`), Booleans (`#t\r\n` / `#f\r\n`), Doubles (`,`), Big numbers (`(`), Bulk errors (`!`), Verbatim strings (`=`), Maps (`%`), Attributes (`|`), Sets (`~`), Pushes (`>`), plus streamed bulk strings and streamed aggregates.
- **Incomplete vs malformed framing (critical for streaming TCP):** In [`Silmaril.Servers.Tcp.h1Read`](../../../Silmaril/Servers/Tcp/Defs.lean), incomplete HTTP/1.1 prefixes and malformed requests both stop reading and set `err = true`; [docs/projects/servers-tcp.md](../servers-tcp.md#open) explicitly flags distinguishing them as open work. For Redis over TCP, the proposed framing decoder should return a **three-way outcome** (`ok frame rest`, `incomplete`, `malformed reason`) so that:
  1. TCP rechunking invariance holds on valid prefixes (following [`Silmaril.Semantics.Streams`](../../../Silmaril/Semantics/Streams/Defs.lean) `limit_eq_of_cofinal` and [`Silmaril.Semantics.Acceptors`](../../../Silmaril/Semantics/Acceptors/Defs.lean) rechunking laws);
  2. A genuine framing error (e.g., non-digit length, negative length other than `-1`, missing `\r\n` after payload, non-bulk element in a command array) triggers immediate protocol error/disconnect semantics rather than waiting forever for more bytes.

### Layer 2: Argv grammar vs `Silmaril.Cli.Args`

Once Layer 1 yields `argv : List ByteArray`, Redis parses command names and options from that vector of raw byte strings. This shares the **grammar-as-data** philosophy of [`Silmaril.Cli.Args`](../../../Silmaril/Cli/Args/Defs.lean) ([CLI guide](../cli.md))—a declarative command specification from which parsing, normalization, and completeness proofs are derived—but differs structurally from POSIX `getopt` / Rust `clap`:

- **No `-f` / `--flag` syntax:** Redis options are ASCII case-insensitive keyword tokens (`NX`, `XX`, `GET`, `EX`, `PX`, `EXAT`, `PXAT`, `KEEPTTL`, `LIMIT`, `WITHSCORES`) that may appear in flexible orders (e.g., `SET k v GET NX PX 5000` and `SET k v PX 5000 NX GET` are both accepted).
- **Binary-safe keys and values:** Unlike UTF-8 CLI strings, Redis keys and values in `argv` are arbitrary `ByteArray`s; only command/subcommand names, keyword tokens, and numeric parameters are parsed as ASCII.
- **Subcommands and variable arity:** Commands can be single-word (`GET key`), two-word subcommands (`CLIENT SETNAME name`, `OBJECT ENCODING key`), variadic (`DEL k1 [k2 ...]`, `MSET k1 v1 [k2 v2 ...]`), or pair-structured (`HSET key f1 v1 [f2 v2 ...]`).
- **Flag-conflict and validation rules belong in the grammar:** For `SET`, `NX` and `XX` are mutually exclusive, and `EX`, `PX`, `EXAT`, `PXAT`, `KEEPTTL` are mutually exclusive; conflicting combinations yield `-ERR syntax error`. Likewise, non-positive TTLs for `EX`/`PX` yield `-ERR invalid expire time in 'set' command`.

### Layer 3: Typed command AST

Layer 2 outputs a validated, protocol-version-independent AST (Proposed shape):

```text
-- Proposed conceptual shape (not yet in Lean):
--   Cmd.get (key : Key)
--   Cmd.set (key : Key) (val : Bytes) (cond : SetCond) (getOld : Bool) (ttl : SetTtl)
--   Cmd.del (keys : List Key) (nonempty : keys ≠ [])
--   Cmd.incrBy (key : Key) (delta : Int64)
--   Cmd.lpush (key : Key) (elems : List Bytes) (nonempty : elems ≠ [])
--   ...
```

Keeping `Cmd` free of wire bytes and unparsed option lists guarantees:
1. **Wire independence:** Proving RESP2 multibulk, inline, and RESP3 codecs is completely decoupled from store invariants.
2. **Exact error attribution:** Framing errors (Layer 1), syntax/arity errors (Layer 2), and runtime/type errors (Layer 3) live in separate error types before being projected to wire replies.

### Worked example: three-layer parse trace

Consider four client byte inputs targeting `SET` and `PING`:

| # | Raw wire bytes | Layer 1 (Framing) | Layer 2 (Argv grammar) | Layer 3 (Typed AST / Error) |
| --- | --- | --- | --- | --- |
| 1 | `*6\r\n$3\r\nset\r\n$1\r\nk\r\n$1\r\nv\r\n$2\r\nnx\r\n$2\r\npx\r\n$4\r\n5000\r\n` | `ok (Array [Bulk "set", Bulk "k", Bulk "v", Bulk "nx", Bulk "px", Bulk "5000"]) rest=[]` | Case-folds `"set"`, `"nx"`, `"px"`; parses `"5000"` as `5000 > 0`; checks no conflicting cond/ttl flags | `ok (Cmd.set "k" "v" .nx false (.px 5000))` |
| 2 | `*6\r\n$3\r\nSET\r\n$1\r\nk\r\n$1\r\nv\r\n$2\r\nNX\r\n$2\r\nXX\r\n$3\r\nGET\r\n` | `ok (Array [Bulk "SET", Bulk "k", Bulk "v", Bulk "NX", Bulk "XX", Bulk "GET"]) rest=[]` | Rejects mutually exclusive `NX` and `XX` | `error (CmdParseError.syntaxError)` → `-ERR syntax error\r\n` |
| 3 | `*2\r\n$3\r\nGET\r\n$3\r\nfo` | `incomplete` (bulk string declared 3 bytes, only 2 received + missing `\r\n`) | Not invoked yet; connection buffers bytes | Wait for next TCP chunk |
| 4 | `PING\r\n` vs `*1\r\n$4\r\nPING\r\n` | Inline: `ok (Inline ["PING"])`; Multibulk: `ok (Array [Bulk "PING"])` — both normalize to `argv = ["PING"]` | Both parse `"PING"` with 0 extra args | Same `ok (Cmd.ping none)` |

Notice that Case 2 is **valid RESP** (Layer 1 succeeds) but **invalid argv grammar** (Layer 2 rejects), whereas Case 3 is **incomplete RESP** (Layer 1 pauses without emitting a protocol error), and Case 4 demonstrates why Layer 1 normalization makes inline and multibulk identical above the wire.

---

## 2. Typed data model and replies

### Keyspace and value model

At the abstract semantic level, a single logical Redis database maps binary-safe keys (`Key := ByteArray` or `List UInt8`, matching [`Silmaril.Data.BytesTrie.BytesMap`](../../../Silmaril/Data/BytesTrie/Defs.lean) for kernel-friendly finite maps) to **tagged values** plus optional **expiry metadata**:

```text
-- Proposed conceptual shape (not yet in Lean):
--   Entry := { value : RedisValue, expireAtMs : Option Nat }
--   Db    := Key → Option Entry   (or canonical BytesMap Entry for executable VM)
--   Store := { dbs : Fin numDbs → Db, nowMs : Nat, ... }
```

Core value constructors (staged per [roadmap.md](roadmap.md)):
- **String (`RedisValue.str : ByteArray`):** Arbitrary binary-safe bytes (up to 512 MiB in upstream Redis, modeled unboundedly at first with optional size-limit profiles). Strings have **no separate integer type tag** in the Redis type system: `TYPE k` returns `string` even after `INCR k`. Instead, integer operations (`INCR`, `DECR`, `INCRBY`, `DECRBY`) parse the byte string as a canonical signed 64-bit base-10 integer (`[-2^63, 2^63 - 1]`, no leading/trailing spaces, no leading `+`, no redundant leading zeros) and store the decimal string back.
  - *First-party evidence:* In pinned Redis `8.12.0` (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, `src/t_string.c:914` `incrDecrCommand`), Redis first runs `checkType(c, o, OBJ_STRING)`, then `getLongLongFromObjectOrReply`, then checks signed 64-bit overflow against `LLONG_MIN` / `LLONG_MAX`, replying `-ERR increment or decrement would overflow` without mutating the key.
- **List (`RedisValue.list : List ByteArray`):** Ordered sequence of binary-safe elements (head/tail push and pop, index, range).
- **Set (`RedisValue.set : Finset ByteArray` or canonical sorted/deduplicated list):** Unordered finite collection of distinct binary-safe members. Because mathematical sets have no wire order, read/pop operations (`SMEMBERS`, `SPOP`, `SRANDMEMBER`) introduce **relational nondeterminism** unless a deterministic representation profile is chosen (see [semantics-and-vm.md](semantics-and-vm.md)).
- **Hash (`RedisValue.hash : Map ByteArray ByteArray`):** Finite map from binary-safe field names to binary-safe values.
- **Sorted Set (`RedisValue.zset`):** Finite map from binary-safe members to IEEE 754 `Float64` scores (excluding NaN), ordered lexicographically by `(score, memberBytes)`.
- **Later stages:** Streams, HyperLogLog, Bitmaps/Bitfields (over Strings), Geospatial (over Sorted Sets).

### Four structural invariants of the Redis data model

1. **Type-tag checking (`WRONGTYPE`):** Type-specific commands check the tag of an existing key before operating. If key `k` holds a value of the wrong type, the command fails with `-WRONGTYPE Operation against a key holding the wrong kind of value` and leaves the store unchanged. Type-agnostic keyspace commands (`DEL`, `UNLINK`, `EXISTS`, `TYPE`, `EXPIRE`, `PEXPIRE`, `TTL`, `PTTL`, `PERSIST`, `RENAME`) operate uniformly across all tags.
2. **Missing-key polymorphism:** An absent key is **not** a `WRONGTYPE` error. Every data type treats an absent key as its empty identity for reads and write-creation (`GET` → null; `INCR` → treats missing as `"0"`, writes `"1"`; `LPUSH` → creates a singleton list; `LLEN` → `0`; `SADD` → creates a singleton set; `HGET` → null).
3. **Empty-container auto-deletion:** Whenever a mutation empties a container value (`LPOP` on a 1-element list, `SREM` removing the last set member, `HDEL` removing the last hash field, `ZREM` removing the last zset member), Redis **deletes the key from the keyspace**. Consequently, `EXISTS k` becomes `0`, `TYPE k` becomes `none`, and a subsequent command of a *different* type on `k` succeeds instead of returning `WRONGTYPE`. (By contrast, an empty **String** `""` is *not* auto-deleted: `SET k ""` leaves `EXISTS k = 1` and `TYPE k = string`.)
4. **Lazy + active expiry transparency:** A key with `expireAtMs ≤ nowMs` must behave identically to an absent key for all keyspace operations (`GET`, `EXISTS`, `TYPE`, `SET NX`, `INCR`, `WRONGTYPE` checks), regardless of whether background active expiry has reclaimed it yet.

### Abstract reply algebra and RESP2 / RESP3 projection

Commands return **abstract semantic replies** independent of the client's negotiated protocol version (`HELLO 2` vs `HELLO 3`):

```text
-- Proposed conceptual shape (not yet in Lean):
--   inductive Reply where
--     | ok                                    -- +OK
--     | simpleString (s : String)             -- +PONG, +string, +none, ...
--     | bulk (b : ByteArray)                  -- $<n>\r\n<b>\r\n
--     | nullBulk                              -- RESP2: $-1\r\n   | RESP3: _\r\n
--     | nullArray                             -- RESP2: *-1\r\n   | RESP3: _\r\n
--     | int (n : Int)                         -- :<n>\r\n
--     | bool (b : Bool)                       -- RESP2: :1/:0     | RESP3: #t/#f
--     | double (x : Float)                    -- RESP2: bulk str  | RESP3: ,<x>\r\n
--     | array (xs : List Reply)               -- *<n>\r\n...
--     | map (kvs : List (Reply × Reply))      -- RESP2: flat *2n  | RESP3: %<n>\r\n...
--     | set (xs : List Reply)                 -- RESP2: *<n>      | RESP3: ~<n>\r\n...
--     | error (code : ErrCode) (msg : String) -- -<CODE> <msg>\r\n
```

Keeping `Reply` abstract and defining two explicit encoders (`encodeResp2` and `encodeResp3`) lets every command theorem be proved **once** against `Reply`, while protocol-version differences (such as `WATCH`-aborted `EXEC` returning `*-1\r\n` in RESP2 vs `_\r\n` in RESP3, or `HGETALL` returning a flat array in RESP2 vs a `%` map in RESP3) are isolated to the wire-projection lemmas.

### Worked examples: typing, Int64 encoding, and empty-container deletion

**Example A (`WRONGTYPE` vs empty-container auto-deletion):**
1. `LPUSH q "a"` on empty DB → key `q` created as `list ["a"]`, reply `:1`.
2. `GET q` → key `q` exists with tag `list ≠ string` → reply `-WRONGTYPE ...`, store unchanged (`q` still `list ["a"]`).
3. `LPOP q` → pops `"a"`, list becomes empty → **key `q` deleted**, reply `$1\r\na\r\n`.
4. `EXISTS q` → `:0`; `TYPE q` → `+none`.
5. `SET q ""` → succeeds (no `WRONGTYPE` because `q` was auto-deleted!), reply `+OK`; `EXISTS q` → `:1` (empty string is *not* auto-deleted).

**Example B (`INCR` decimal/Int64 boundary):**
1. `INCR c` on absent `c` → `c := str "1"`, reply `:1`.
2. `SET c "9223372036854775807"` (`Int64.maxValue`) → reply `+OK`.
3. `INCR c` → signed 64-bit overflow check triggers → reply `-ERR increment or decrement would overflow`, `c` remains `"9223372036854775807"`.
4. `SET c "01"` (non-canonical leading zero) or `SET c "hello"` → `INCR c` → reply `-ERR value is not an integer or out of range`, store unchanged.

## Reconciliation hooks

When the **First Lean slice** and **Reference coverage inventory** PRs land, update this document at:
- **Section 1 table:** Replace the "Proposed" input/output descriptions with links to the landed RESP decoder, argv parser, and command AST `Defs.lean` / `Thms.lean` modules.
- **Section 2 data model:** Replace the conceptual `Entry` / `Store` / `Reply` snippets with exact Lean type names and link the actual `Defs.lean` headers.
- **Section 2 worked examples:** Mark which examples are checked by `#guard` or kernel-evaluated tests in the landed slice.
