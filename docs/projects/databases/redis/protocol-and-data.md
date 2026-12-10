# Protocol layers, typed data model, and replies

This document reconciles the front-end parsing boundary (**RESP multibulk framing vs argv grammar vs typed AST**) and the **typed data model and reply algebra** with the Lean modules checked on `main` (#5848, #5894) and the pinned Redis OSS `8.12.0` reference inventory (#5852). Sections explicitly separate **Checked on `main`**, **Empirical Redis OSS 8.12.0 evidence**, and **Open scope**.

---

## 1. Three-layer parsing boundary: RESP framing vs argv grammar vs AST

Separating wire framing, command argument parsing, and typed execution keeps framing errors distinct from command syntax errors and runtime errors, and allows each layer to be proved against its own declarative grammar:

| Layer | Checked on `main` | Declarative grammar & parser | Exact equivalence theorem | Open scope |
| --- | --- | --- | --- | --- |
| **1. Wire framing** | [`Resp/Defs.lean`](../../../../Silmaril/Servers/Redis/Resp/Defs.lean), [`Resp/Thms.lean`](../../../../Silmaril/Servers/Redis/Resp/Thms.lean) (#5848, #5894) | `Resp.Frame wire argv`, `Resp.readFrame`, `Resp.parseFrame?`, `Resp.FramingError` (`.incomplete \| .invalid`) | `Resp.readFrame_iff`, `Resp.parseFrame_iff`, `Resp.readFrame_append` | Inline protocol, `*0` / `*-1` no-command frames, null bulk args, RESP3 wire tags, response encoders, streaming `Servers.Tcp` transport |
| **2. Argv grammar** | [`Syntax/Defs.lean`](../../../../Silmaril/Servers/Redis/Syntax/Defs.lean), [`Syntax/Thms.lean`](../../../../Silmaril/Servers/Redis/Syntax/Thms.lean) (#5848) | `Syntax.Parses argv command`, `Syntax.parse : List Bytes → Except Syntax.Error Command` | `Syntax.parse_iff` (composed with Layer 1 via `Resp.parseRequest_iff`) | Remaining ~710 commands in [redis-c1 inventory](../../redis-c1/README.md), `SET` flags (`NX`/`XX`/`GET`/`EX`/`PX`/`EXAT`/`PXAT`/`KEEPTTL`), counted `LPOP`, subcommands |
| **3. Typed command AST** | [`Syntax/Defs.lean`](../../../../Silmaril/Servers/Redis/Syntax/Defs.lean), [`Redis/Defs.lean`](../../../../Silmaril/Servers/Redis/Defs.lean) (#5848) | `Command` (`get`, plain `set`, nonempty variadic `del`/`lpush`, count-free `lpop`) consumed by `step` | `error_preserves_store`, `run_legal`, `run_occurrences` | Integer commands (`INCR`/`DECR`), Sets, Hashes, Sorted Sets, expiry, `MULTI`/`EXEC`/`WATCH`, Lua |

### Layer 1: Checked multibulk wire grammar (`Silmaril.Servers.Redis.Resp`, #5894)

In [`Silmaril/Servers/Redis/Resp/Defs.lean`](../../../../Silmaril/Servers/Redis/Resp/Defs.lean), bytes are modeled as `Bytes := List UInt8` (from `Syntax/Defs.lean`), supporting arbitrary binary payloads including empty byte strings, `0x00` (NUL), embedded CRLF (`[0x0d, 0x0a]`), and non-UTF-8 octets.

**Checked grammar definitions (`Silmaril.Servers.Redis.Resp`):**

- **Reference caps (Redis OSS `8.12.0` default authenticated ordinary client):**
  - `maxArgumentCount : Nat := 2147483647` (`INT_MAX`, 32-bit signed cap).
  - `maxBulkLength : Nat := 512 * 1024 * 1024` (`536870912`, 512 MiB default bulk cap).
- **Canonical decimal & CRLF productions (`Resp.Grammar`):**
  - `crlf : Bytes := [0x0d, 0x0a]`, `isDigit` (`0x30..0x39`), `decimalValue`.
  - `Decimal (digits : Bytes) (value : Nat) : Prop` — nonempty ASCII digits with no redundant leading zero (`digits.head? = some 0x30 → digits.length = 1`), matching the nonnegative syntax of Redis's `string2ll`.
  - `LengthLine (lower upper : Nat) (wire : Bytes) (length : Nat) : Prop` — canonical decimal digits followed by literal `crlf` with `lower ≤ length ∧ length ≤ upper`.
  - `Bulk (wire payload : Bytes) : Prop` — `'$'` (`0x24`), a `LengthLine 0 maxBulkLength` equal to `payload.length`, exact payload octets, and trailing `crlf`.
  - `Bulks : Bytes → List Bytes → Prop` — concatenation of bulk elements matching an `argv` list.
- **Whole-frame and composed request grammars:**
  - `Frame (wire : Bytes) (argv : List Bytes) : Prop` — `'*'` (`0x2a`), `LengthLine 1 maxArgumentCount` matching `argv.length` (positive count), and `Bulks body argv`.
  - `Request (wire : Bytes) (command : Command) : Prop := ∃ argv, Frame wire argv ∧ Syntax.Parses argv command`.
- **Pure readers and error classification:**
  - `FramingError`: `.incomplete` (input ended while the reader still expected bytes) vs `.invalid` (unexpected byte, noncanonical decimal, or out-of-range length).
  - `readFrame (bytes : Bytes) : Except FramingError (List Bytes × Bytes)` — reads one frame and returns the unconsumed suffix (which may carry pipelined requests).
  - `parseFrame? (bytes : Bytes) : Option (List Bytes × Bytes) := (readFrame bytes).toOption` — merges both framing errors to `none`.
  - `Resp.Error`: `.malformedFrame | .trailingBytes | .command (error : Syntax.Error)`.
  - `parseRequest (bytes : Bytes) : Except Resp.Error Command` — requires exactly one complete frame (`rest = []`), then applies `Syntax.parse`.

**Checked theorems ([`Silmaril/Servers/Redis/Resp/Thms.lean`](../../../../Silmaril/Servers/Redis/Resp/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `Resp.readFrame_iff` | `readFrame bytes = .ok (argv, rest) ↔ ∃ wire, Frame wire argv ∧ bytes = wire ++ rest` |
| `Resp.readFrame_append` | `readFrame bytes = .ok (argv, rest) → readFrame (bytes ++ more) = .ok (argv, rest ++ more)` |
| `Resp.parseFrame_iff` | `parseFrame? bytes = some (argv, rest) ↔ ∃ wire, Frame wire argv ∧ bytes = wire ++ rest` |
| `Resp.parseRequest_iff` | `parseRequest bytes = .ok command ↔ Request bytes command` |

`readFrame_append` establishes prefix stability for pipelining and incremental buffering: once a frame completes, appending arbitrary trailing bytes extends only the unconsumed suffix.

**Empirical Redis OSS `8.12.0` comparison (not proved equivalent to the C binary):**

Pinned Redis OSS `8.12.0` (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, [`src/networking.c:3401-3618`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3401-L3618), [`src/util.c:477-552`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L477-L552), [`src/config.c:4385`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4385)) motivates the caps and `string2ll` nonnegative decimal syntax, and differs from the checked Lean grammar in three documented respects (also observed empirically against the pinned image in #5894):

1. **Delimiter strictness:** `Resp.Grammar` requires literal CRLF (`[0x0d, 0x0a]`) at every delimiter. The pinned C reader searches for `CR` and skips one byte in headers, and skips two bytes after a bulk payload.
2. **Nonpositive counts and inline protocol:** `Resp.Frame` covers command-bearing frames (`1 ≤ argc ≤ maxArgumentCount`). It omits Redis's no-command handling of `*0\r\n` / `*-1\r\n` and `processInlineBuffer` (`src/networking.c:3250`, non-`*` leading byte).
3. **Pure-reader abstraction:** `readFrame` inspects accumulated bytes eagerly and abstracts from Redis's query-buffer limits, authentication gates, receive state, runtime configuration changes, and error/close timing.

### Layer 2: Checked argv grammar (`Silmaril.Servers.Redis.Syntax`, #5848)

In [`Silmaril/Servers/Redis/Syntax/Defs.lean`](../../../../Silmaril/Servers/Redis/Syntax/Defs.lean):

- `CommandName`: `get | set | del | lpush | lpop`.
- `Command`: `get (key)`, `set (key) (value)`, `del (key) (more : List Key)`, `lpush (key) (value) (more : List Bytes)`, `lpop (key)`.
- `foldName`: ASCII lowercase-to-uppercase folding (`0x61..0x7a ↦ byte - 0x20`) applied **only** to the command name token; keys, values, and list elements remain raw binary `Bytes`.
- `Syntax.Parses (argv : List Bytes) (command : Command) : Prop := ∃ word, foldName word = command.name.token ∧ argv = word :: arguments command`.
- `Syntax.Error`: `.missingCommand | .unsupportedCommand | .wrongArity (name : CommandName)`.
- `Syntax.parse : List Bytes → Except Syntax.Error Command`.

**Checked theorem ([`Silmaril/Servers/Redis/Syntax/Thms.lean`](../../../../Silmaril/Servers/Redis/Syntax/Thms.lean)):**

- `Syntax.parse_iff (argv : List Bytes) (command : Command) : parse argv = .ok command ↔ Parses argv command`.

### Worked examples: checked wire and argv traces ([`Checks.lean`](../../../../Silmaril/Servers/Redis/Checks.lean))

Every row below is checked directly in [`Silmaril/Servers/Redis/Checks.lean`](../../../../Silmaril/Servers/Redis/Checks.lean) using `key := [0, 255]` and `payload := [13, 10, 255, 0]`:

| Case | Wire / argv input | Checked Lean outcome |
| --- | --- | --- |
| Binary mixed-case `SET` | `*3\r\n$3\r\nsEt\r\n$2\r\n<0,255>\r\n$4\r\n<13,10,255,0>\r\n` (`setFrame`) | `Resp.parseRequest setFrame = .ok (.set key payload)` and `Resp.Request setFrame (.set key payload)` |
| Empty bulk key | `*2\r\n$3\r\nGET\r\n$0\r\n\r\n` (`getFrame`) | `Resp.parseRequest getFrame = .ok (.get [])` |
| Pipelined frames + partial 3rd | `setFrame ++ getFrame ++ [0x2a]` | Two successive `Resp.readFrame` calls yield `argv₁ = ["sEt", key, payload]`, `argv₂ = ["GET", []]`, and remaining suffix `[0x2a]` |
| Proper prefixes & retry | Every `setFrame.take n` (`n < setFrame.length`), `getFrame.dropLast` | `.error .incomplete`; appending `[0x0a]` succeeds (`.ok (["GET", []], [])`), while appending `[0x00]` returns `.error .invalid` |
| Trailing bytes | `setFrame ++ [0]` | `Resp.parseFrame?` returns `some (argv, [0])`, while `Resp.parseRequest` returns `.error .trailingBytes` |
| Canonical decimals & caps | `$02\r\nab\r\n`, `*0\r\n`, `$-1\r\n`, `*+1\r\n`, `*2147483648\r\n`, `$536870913\r\n`, `$9223372036854775808\r\n`, `*1\rX` | All `.error .invalid` (and `.error .malformedFrame` via `parseRequest`); inclusive caps `*2147483647\r\n` and `$536870912\r\n` return `.error .incomplete` |
| Command/arity errors | `*1\r\n$3\r\nGET\r\n`, `["LPOP", key, "2"]`, `["PING"]`, `[]` | `.error (.command (.wrongArity .get))`, `.error (.wrongArity .lpop)`, `.error .unsupportedCommand`, `.error .missingCommand` |

**Open scope for Layer 2 (not yet modeled on `main`):** Keyword-option grammars for `SET` (`NX`/`XX`/`GET`/`EX`/`PX`/`EXAT`/`PXAT`/`KEEPTTL`), counted `LPOP key count`, two-word subcommands, and the remaining families cataloged in [docs/projects/redis-c1/coverage.toml](../../redis-c1/coverage.toml) (where the grammar-as-data discipline of [`Silmaril.Cli.Args`](../../../../Silmaril/Cli/Args/Defs.lean) remains a candidate pattern).

---

## 2. Typed data model and replies

### Checked core model (`Silmaril.Servers.Redis`, #5848)

In [`Silmaril/Servers/Redis/Defs.lean`](../../../../Silmaril/Servers/Redis/Defs.lean), the checked model covers one logical database on a single server with atomic commands and no expiry or background mutations:

```lean
inductive Value where
  | string (bytes : Bytes)
  | list (head : Bytes) (tail : List Bytes)

abbrev Store := Key → Option Value
def Store.empty : Store := fun _ => none
def Store.write (store : Store) (key : Key) (value : Option Value) : Store := ...

inductive ExecutionError where
  | wrongType

inductive Reply where
  | ok
  | null
  | bulk (bytes : Bytes)
  | integer (value : Nat)
  | error (reason : ExecutionError)
```

- **Nonempty list invariant by construction:** `Value.list head tail` always holds at least one element. Popping the last element (`LPOP` on `.list head []`) writes `none` to the key (`store.write key none`), enforcing **empty-container auto-deletion** structurally rather than as an external side condition. By contrast, `Value.string []` (an empty byte string) stays present in the store (`some (.string []) ≠ none`).
- **Missing-key polymorphism:** An absent key (`store key = none`) returns `.null` on `GET` and `LPOP`, creates a new list on `LPUSH`, creates a string on `SET`, and adds `0` on `DEL`—never returning `.wrongType`.
- **`WRONGTYPE` and store preservation:** `GET` on a list, and `LPUSH`/`LPOP` on a string, return `.error .wrongType` without modifying the store. `SET` overwrites any existing value, including a list. `deleteKeys` removes each present key once so repeated keys in `DEL k k ...` increment the returned count at most once.
- **Checked theorem ([`Silmaril/Servers/Redis/Thms.lean`](../../../../Silmaril/Servers/Redis/Thms.lean)):**
  - `error_preserves_store {store next : Store} {command : Command} {reason : ExecutionError} (h : step store command = (.error reason, next)) : next = store`.
- **Abstract replies:** `Reply` has a single `.null` constructor and no RESP2/RESP3 wire encoder on `main` yet.

**Checked execution traces ([`Checks.lean`](../../../../Silmaril/Servers/Redis/Checks.lean)):**

1. `[(0, .lpush key [] [payload]), (1, .get key), (2, .lpop key), (3, .lpop key), (4, .lpop key)]` from `Store.empty`:
   - `LPUSH` pushes `[]` then `payload` left-to-right (`payload` becomes head), replying `.integer 2`.
   - `GET` hits the list tag → `.error .wrongType` (store preserved).
   - Two `LPOP`s return `.bulk payload`, then `.bulk []` and delete `key` (`final key = none`).
   - Third `LPOP` sees absent key → `.null`.
2. `[(0, .set key payload), (1, .lpush key [] []), (2, .lpop key), (3, .get key), (4, .del key [key, []])]` from `Store.empty`:
   - `LPUSH` and `LPOP` return `.error .wrongType`, leaving `key` intact (`GET` returns `.bulk payload`).
   - Variadic `DEL key [key, []]` removes `key` once, ignores the duplicate `key` and missing `[]`, and returns `.integer 1`.
3. `[(0, .lpush key [] []), (1, .set key payload), (2, .get key)]` from `Store.empty`:
   - `SET` overwrites the existing list with a string (`[.integer 1, .ok, .bulk payload]`).

### Empirical Redis OSS `8.12.0` evidence & open data-model scope

The following Redis data-model features are **not yet modeled in Lean on `main`**; empirical details come from pinned Redis OSS `8.12.0` (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`) and [docs/projects/redis-c1/README.md](../../redis-c1/README.md):

- **Int64 decimal string commands (`INCR`, `DECR`, `INCRBY`, `DECRBY` — empirical evidence, open scope):** Redis has no separate integer key type tag (`TYPE` returns `string`). In pinned Redis `8.12.0` (`src/t_string.c:914` `incrDecrCommand`), Redis checks `OBJ_STRING`, parses a canonical signed 64-bit decimal integer (`[-2^63, 2^63 - 1]`), and rejects overflow against `LLONG_MIN`/`LLONG_MAX` with `-ERR increment or decrement would overflow` without mutating the key.
- **Unordered & keyed collections (open scope):** Sets (`SMEMBERS`, `SPOP`, `SRANDMEMBER`), Hashes (`HSET`, `HGET`, `HDEL`, `HGETALL`), Sorted Sets (`ZADD`, `ZRANGE`, IEEE 754 scores), Streams, Bitmaps/Bitfields, HyperLogLog, Geospatial, in-tree Vector Sets (13 registrations), and the four bundled modules (225 standalone entries across RedisBloom, RediSearch, RedisJSON, RedisTimeSeries).
- **Expiry metadata & clock ticks (open scope for core integration):** Key/hash-field/set-member expiry (`EXPIRE`, `PEXPIRE`, `EXPIREAT`, `PEXPIREAT`, `TTL`, `PTTL`, `PERSIST`, `SET ... EX/PX/EXAT/PXAT/KEEPTTL`) and lazy/active expiry transparency (a separate standalone millisecond-snapshot key-lifetime slice landed in #5946 [`Lifetime/Thms.lean`](../../../../Silmaril/Servers/Redis/Lifetime/Thms.lean) without integration into `Resp`, `Syntax`, `Trace`, or concurrent histories).
- **Concrete finite store & wire reply encoders (open scope):** Abstract `Store := Key → Option Value` admits arbitrary initial maps (while finite traces from `Store.empty` touch only finitely many keys); a concrete kernel-friendly `BytesMap` store projection and separate RESP2 vs RESP3 reply encoders (`$-1` / `*-1` vs `_\r\n`, flat arrays vs `%` maps / `~` sets) remain planned work.
