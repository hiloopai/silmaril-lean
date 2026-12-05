# Redis C1 Stage B4: reusable clocked multi-database transactions

> **Landing status (merged on `main`):**
> Stage B4 landed in
> [PR #6837](https://github.com/hiloopai/silmaril-lean/pull/6837)
> (merge commit `1bf9080459841c9e6735a74329ba7b1207bc165f`, PR head
> `c9211db0611be791e2830027f6cf282f83559a4e`; PR CI run
> [`46687667537`](https://github.com/hiloopai/silmaril-lean/actions/runs/46687667537)
> green: `changes`, `helpers / helpers`, `lean / check on prove`, `CI`, and
> `CI time budget / budget` `SUCCESS`).

This experimental profile extends
[Stage B1 (`Data.ClockedStore`)](clocked-store.md),
[Stage B2 (`ClockedArgv` / `WireHistory.Clocked` / `WireExec.Clocked`)](clocked-replay.md),
and [Stage B3 (`ClockedSession` / `ClockedSession.Wire`)](clocked-session.md)
with reusable clocked multi-database transactions for fixed live ordinary
clients on a standalone primary. It targets Redis OSS **8.12.0 GA**, pinned at
source commit [`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`][server] and
`linux/amd64` runtime image digest
`sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` in
[reference.json](../reference.json). It is purely additive: B1–B3 modules,
legacy `Transaction`/`SessionTransaction`, and the clock-free sequential shards
remain unchanged.

## Layer separation and exported modules

Do **not** combine counts across the typed B4 core, bounded wire layer, B3
clean layer, or legacy `SessionTransaction` layer, and do not read any layer
count as complete Redis command or option coverage.

| Layer | Module(s) | Scope | Relationship to prior layers |
| --- | --- | --- | --- |
| Typed reusable clocked transactions | `ClockedTransaction` ([Defs][b4-defs], [Thms][b4-thms], [Replay][b4-proof]) | `State := ⟨server, queues⟩` reusing `Transaction.Dispatch.stepWith` and `ClockedSession.Wire.execute`, plus B4 handler errors (`invalidRangeInteger`, `invalidScoreBound`) and dispatch rejections (`SessionTransaction.Rejection`, `dataWrongArity`) | Reuses `Transaction.Dispatch.Queue` and `ClockedSession.Server`; arbitrary repeated `MULTI`/`EXEC`/`DISCARD`/abort lifecycles per client |
| Bounded framed wire replay | `ClockedTransaction.Wire` ([Defs][b4-wire-defs], [Thms][b4-wire-thms], [Replay][b4-wire-proof]) | Inline + canonical positive RESP2 framing over flat `WireHistory.ClientLog`, B3's **25** handler names (`SELECT`, `PING`, `ECHO`, 22 B2 data names), **3** transaction controls (`MULTI`, `EXEC`, `DISCARD`), and **1** audited absent name (`SILMARIL-B4-NO-SUCH-COMMAND`) | Reuses `WireHistory.decodeFrameWithAt` / `decodeLogWithAt`, `ClockedSession.Wire.decode`, and `Trace.scSchedule?` |
| Scoped B3 clean & legacy overlaps | `ClockedTransaction.Overlap` ([Defs][b4-ov-defs], [Thms][b4-ov-thms], [Clean][b4-ov-clean], [CleanWire][b4-ov-cleanwire], [Legacy][b4-ov-legacy]) | (1) Exact typed & framed B3 clean embedding (`replay_b3`, `framed_b3`, `wireReplay_b3`); (2) fixed-clock persistent typed `SessionTransaction` embedding (`dispatch_legacy`, `run_legacy`) | Connects B4 to `ClockedSession.Wire` and legacy `SessionTransaction` (which embeds DB0 `Transaction`) |
| Kernel checks & axiom audit | [Checks][b4-checks], [ClockedTransactionAxioms][b4-axioms] | Executable `#guard` scenarios and `#print axioms` over all **36** public theorems across `Thms`, `Wire.Thms`, and `Overlap.Thms` | Standalone verification roots |

## Bounded frames and exact out-of-profile exclusions

`ClockedTransaction.Wire` separates per-frame parsing, per-log exhaustion,
bounded argv exclusions, command-table dispatch rejections, and admitted
handler errors. Any frame-parser error or `Exclusion` carries **no inferred
Redis reply**.

### 1. Per-frame parsing, ignored frames, and per-log byte exhaustion

- **Per-frame parsing (`Wire.decodeFrame`):**
  `WireHistory.decodeFrameWithAt limits.maxBulkLen (decode limits)` parses one
  frame and returns `Except Resp.FramingError (Except Exclusion Action × Bytes)`
  with the unconsumed suffix. It admits the inline line grammar (64 KiB prefix
  cap) and canonical positive RESP2 arrays of bulk strings (`1 ≤ count ≤
  maxArgumentCount`, `INT_MAX` cap, each bulk ≤ `limits.maxBulkLen` under
  `Limits.Valid`), with ASCII command names in scope (no route for Redis's
  `POST`/`HOST:` close path or binary lookalikes). Malformed frames (e.g.,
  `*1\r\n!0\r\n`, where Redis replies with a protocol error and closes the
  connection) and incomplete frames fail at `Wire.readFrameAt` (`.error _`).
- **Ignored frames — live Redis vs. Lean:** Live Redis 8.12.0 ignores **both**
  empty inline lines (`\r\n`) and nonpositive RESP2 array counts (`*0\r\n`,
  `*-1\r\n`) without dispatching a command ([pinned parser][networking-c-parser]).
  In Lean, these are excluded at **different layers**:
  - `*0\r\n` / `*-1\r\n` fail at **frame parse** because `Resp.readFrameAt`
    requires `1 ≤ count ≤ maxArgumentCount` (`.error .invalid`).
  - `\r\n` parses via `Inline.readFrame` as `argv = []` and is rejected at
    **argv classification** (`Exclusion.emptyArgv`).
- **Per-log byte exhaustion and slot order (`decodeClient`, `decodeHistory`, `Framed`):**
  Separate from per-frame parsing, `decodeLogWithAt` / `Decodes` requires
  `log.bytes` and `log.slots` to be exhausted together with **no trailing
  bytes**. `decodeHistory` / `Framed` additionally requires duplicate-free
  client IDs (`(clients.map ClientLog.client).Nodup`) and strict per-client
  invocation and return order
  `log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned)`
  (allowing pipelined invocations whose replies stay in frame order).

### 2. Bounded host/wire representation, receive gate, and operational gates

- **Argv bounds (`Exclusion.argvBounds`):** Any argv failing
  `ClockedArgv.Fits limits argv` (including bulk lengths exceeding
  `limits.maxBulkLen`; Redis default `proto-max-bulk-len` is 512 MiB) is
  excluded as `Exclusion.argvBounds`.
- **Receive gate (outside completed-frame replay):** At every receive, Redis
  checks that buffered query bytes (including read-ahead frames) **plus** argv
  bytes retained in `MULTI` fit `client-query-buffer-limit` (default 1 GiB;
  [pinned receive gate][networking-c-qbuf]). This depends on network chunking
  and cannot be reconstructed from completed frame order; live comparison
  assumes the gate never fires (`probe_clocked_transaction.py ingress` observes
  connection closure when two 600 KB `SET` frames exceed a 1 MiB limit).
- **Host/rounding premises and excluded operational gates:** Authenticated,
  ordinary standalone-primary clients; well-formed initial `Server`;
  `Limits.Valid`; `multiState.count` fitting C `int` with successful
  allocations; B2/B3 LP64 and signed `+500` `TTL`/`EXPIRETIME` rounding
  premises (`RoundingSafe`). Excluded operational gates: ACL changes/denials,
  `CLIENT PAUSE`, loading, OOM/eviction, persistence/replica write gates,
  Cluster mode, Pub/Sub subscriptions, and module filters/callbacks.

### 3. Audited absent name vs. general unknown/unsupported names

- **One audited absent name (`unknownToken`):** Only the pinned ASCII token
  `Wire.unknownToken := ascii "SILMARIL-B4-NO-SUCH-COMMAND"` maps to
  `.ok (.rejected (.session (.transaction .unknownCommand)))`.
- **General unknown/unsupported forms (`Exclusion.outsideProfile`):** Any other
  unclassified name — and any out-of-profile form passing command-table arity
  (e.g., optional `SET` flags or counted `LPOP k 2`) — throws
  `Exclusion.outsideProfile` because unclassified names could name live Redis
  commands.

### 4. Dispatch rejections vs. bad-arity `EXEC` vs. admitted handler errors

B4 models Redis 8.12.0's split between command-table lookup/arity checks
([pinned dispatch][server-c-dispatch], [pinned queue/EXEC][multi-c-queue]) and
handler-time validation:

| Category | Exact B4 representation | Queue & server effect |
| --- | --- | --- |
| **Dispatch rejection (non-aborting)** | `.rejected (.dataWrongArity name)` (`dataArity`: exact positive / negative-minimum arities for the 22 B2 data names), `.rejected (.session .selectWrongArity \| .echoWrongArity)`, `.rejected (.session (.transaction (.wrongArity .multi \| .discard)))`, `.rejected (.session (.transaction .unknownCommand))` (`Rejection.aborts = false`) | Replies `.error (.rejected reason)`. Leaves `.idle` idle; marks open `.multi rev _` **dirty** (`.multi rev true`) without closing it. Leaves `Server` unchanged. |
| **Bad-arity `EXEC` (immediate abort)** | `.rejected (.session (.transaction (.wrongArity .exec)))` (`Rejection.aborts = true`, `Closes`) | Immediately replies `.error (.execAbort .wrongArity)` and transitions queue to `.idle` with `slots = []` and `Server` unchanged — whether `.idle`, clean `.multi`, or dirty `.multi` (`dispatch_bad_exec`, `dispatch_cold_close`). |
| **Nested `MULTI`** | `.multi` while in `.multi rev dirty` | Replies `.error .nestedMulti` and leaves `.multi rev dirty` intact (does **not** dirty a clean queue). |
| **Pre-lookup admitted handler errors** | `.command (.session (.handlerError reason))` (`SELECT` malformed/overflow, `PING` ≥ 2 args); out-of-range `SELECT` (`execute_select_outOfRange`); `.command .invalidRangeInteger` (`GETRANGE`/`SUBSTR`/`SETRANGE` malformed integer); `.command .invalidScoreBound` (`ZCOUNT` case-insensitive `"BAD"`/`"(BAD"`); `ValueCommand` with `reachesLookup = false` (e.g. negative-offset `SETRANGE`); `setExpiry` option/integer/overflow errors | Queued during `MULTI` (`.queued`), do **not** dirty the queue, occupy their own FIFO slot during `EXEC`, do not roll back other slots, and leave `Server` unchanged. |
| **Lookup-time admitted handler errors** | Handler errors occurring after `db.cleanup .lookup key` in `Data.ClockedStore.step` (`stepValue` with `reachesLookup = true` and `stepSorted` — e.g. `WRONGTYPE`, string-length limit errors) | Queued during `MULTI`, do **not** dirty the queue, occupy their own FIFO slot without rollback, and **can passively expire an overdue retained entry on `key`** (`deadline < now`) during lookup. |

## Transaction lifecycle, locality, `EXEC` snapshot, and exact state

`ClockedTransaction.State` ([Defs][b4-defs]) pairs `ClockedSession.Server` with
`queues : Nat → Transaction.Dispatch.Queue (Invocation Handler)`, initialized
at `State.start server := ⟨server, fun _ => .idle⟩`.

- **Repeated lifecycle & prefix recovery:** Flat `WireHistory.ClientLog` and
  `Transaction.Dispatch.Queue` support arbitrarily many interleaved unbatched
  commands, clean `MULTI`/`EXEC`, dirty `EXECABORT`, bad-arity `EXEC`, and
  `DISCARD` cycles per client. `dispatch_queue` and `replay_queue` prove that
  folding `queueFrame client` over any prefix recovers `final.queues client`
  across all earlier `EXEC`, abort, and `DISCARD` boundaries.
- **Dirty `QUEUED` and `DISCARD` cleanup:** After a dirtying rejection,
  admitted commands still reply `.queued` while preserving `rev` and `dirty =
  true` (`dispatch_dirty_command`). Clean-arity `EXEC` on a dirty queue replies
  `.error (.execAbort .previousErrors)`, `slots = []`, `Server` unchanged, and
  resets to `.idle` (`dispatch_dirty_exec`, `dispatch_cold_close`). `DISCARD`
  clears any open queue (clean or dirty) to `.idle` with `.ok` and no `Server`
  effect (`dispatch_closes`, `dispatch_cold_close`); idle `DISCARD` replies
  `.error .discardWithoutMulti`.
- **Locality:** `dispatch_peer` and `batch_peer` prove every other client's
  queue and DB selection are preserved across dispatch and every `EXEC` slot.
  `execute_other_connection` and `execute_other_database` prove each handler
  touches at most the issuing client's selected DB.
- **Queued `SELECT`, one-snapshot `EXEC`, FIFO origins, and exact data state:**
  Correct-arity `SELECT` queues without changing selection. At clean `EXEC`,
  `exec_from_prefix` and `dispatch_exec` execute `rev.reverse` via
  `BatchReplay` / `runBatch` at the single entry snapshot `mid.server.now`
  (`execute_now`, `batch_now`, `exec_from_prefix`). A successful queued
  `SELECT` (`execute_select_ok`, under `s.WellFormed`, `0 ≤ index.toInt`,
  `index.toInt.toNat < s.session.dbCount`) routes all remaining FIFO slots to
  the new DB and persists after `EXEC`. Each `ExecutedSlot` retains its full
  `origin : Invocation Handler` (`id`, `client`, `command`, `invoked`,
  `returned`), `reply`, and `after : Server`, with `batch_origins` and
  `replay_queue_owner` proving FIFO origin order and client ownership, and
  `execute_data` proving exact B1 `Data.ClockedStore.step` replies, retained
  values, and deadlines on the selected DB.

## Exact overlaps: scoped B3 clean vs. fixed-clock persistent legacy

`ClockedTransaction.Overlap` ([Defs][b4-ov-defs], [Thms][b4-ov-thms]) provides
two separate bridges:

1. **Scoped B3 clean overlap (`Overlap.Clean`):** `replay_b3` lifts any
   accepted B3 clean `ClockedSession.Wire.Replay` to `ClockedTransaction.run`
   preserving exact replies, FIFO invocations, per-slot stores/selections,
   snapshots, and final state. `framed_b3` and `wireReplay_b3` require
   **`bound : 5 ≤ limits.maxBulkLen`** (so inline `MULTI`/`EXEC` satisfy B4's
   bulk bound) and flatten `WireExec.ClientLog` via `Clean.liftClientLog` while
   preserving `choices.map shape = schedule.map shape` and lifted observations.
2. **Typed persistent fixed-clock legacy overlap (`Overlap.Legacy`):**
   `dispatch_legacy` and `run_legacy` embed
   `SessionTransaction.Server Store Redis.Command` at a **single fixed**
   `now : Millis` with **persistent (no-deadline) entries**
   (`ClockedSession.Overlap.ofSession now s.session`) and a caller-supplied
   `position : Nat → Nat × Nat` for pending and new occurrence IDs, agreeing on
   `Legacy.observedReplies` and final `State`. Unlike B3A's
   `ClockedSession.Overlap.run_legacy` (which allowed monotone advances and
   samples), B4's `Overlap.run_legacy` has no advance/sample events in
   `Legacy.tape`. It composes with the DB0 `Transaction` → `SessionTransaction`
   embedding.

## Reusable relational and VM tape seam

- **Supplied SC choices and environment samples:**
  `Schedule := List (Event Nat)` supplies zero-based indices into the remaining
  framed history for `Trace.scSchedule?`, monotone `.advance now` timestamps
  (`s.server.now.val ≤ now.val`), and explicit `.sample db key` active-expiry
  samples.
- **Partial recognizer vs. free scheduler:** `Wire.runWire` is an executable
  partial recognizer (`Wire.runWire_iff : runWire ... = some (log, final) ↔
  WireReplay ...`), paired with `Wire.wireReplay_order` (framed `SCOrder` and
  `shape` preservation) and `Wire.wireReplay_complete` (every `SCOrder`-legal
  replay of framed calls with legal environment events has an executable
  `Schedule` preserving `shape`). B4 does **not** implement an autonomous
  scheduler, clock generator, or `activeExpireCycle` daemon.
- **Serial `EXEC` and non-refinement boundary:** No scheduling, clock, or
  sample boundary exists inside `EXEC`. **Non-claims:** no `WATCH`/`UNWATCH`
  semantics, no wire reply serializer (replies are logical), no network/socket
  or query-buffer-limit refinement, and **no Redis C refinement theorem**.

## Verification ledger (formal proofs vs. finite runtime probes)

### 1. Lean theorems, `#guard` checks, and axiom audit

- **`ClockedTransaction.Thms`** ([source][b4-thms], [`Replay.lean`][b4-proof]) —
  **24 public theorems:** `runBatch_iff`, `execute_now`,
  `execute_other_connection`, `execute_other_database`, `batch_origins`,
  `batch_now`, `batch_peer`, `runStep_iff`, `run_iff`, `dispatch_exec`,
  `dispatch_closes`, `dispatch_no_batch`, `dispatch_queue`, `replay_queue`,
  `dispatch_peer`, `dispatch_cold_close`, `replay_queue_owner`,
  `exec_from_prefix`, `execute_data`, `execute_select_ok`,
  `dispatch_dirty_command`, `dispatch_dirty_exec`, `dispatch_bad_exec`,
  `execute_select_outOfRange`.
- **`ClockedTransaction.Wire.Thms`** ([source][b4-wire-thms],
  [`Wire/Replay.lean`][b4-wire-proof]) — **7 public theorems:** `decode_iff`,
  `decodeClient_iff`, `decodeHistory_iff`, `tape_iff`, `runWire_iff`,
  `wireReplay_complete`, `wireReplay_order`.
- **`ClockedTransaction.Overlap.Thms`** ([source][b4-ov-thms],
  [`Clean.lean`][b4-ov-clean], [`CleanWire.lean`][b4-ov-cleanwire],
  [`Legacy.lean`][b4-ov-legacy]) — **5 public theorems:** `replay_b3`,
  `framed_b3`, `wireReplay_b3`, `dispatch_legacy`, `run_legacy`.
- **Axiom audit:** [`tests/servers/redis-data/ClockedTransactionAxioms.lean`][b4-axioms]
  audits all **36** public theorems above (only `propext`, `Classical.choice`,
  `Quot.sound`; PR #6837 CI run
  [`46687667537`](https://github.com/hiloopai/silmaril-lean/actions/runs/46687667537)
  green).
- **Executable `#guard` fixtures ([`Checks.lean`][b4-checks]):** Two-client
  interleaved scenario (`clientA` 17 frames, `clientB` 4 frames, `t10 → t20 →
  t25`) covering dirty `QUEUED` (`dirtyRev = [2, 1]`), immediate `EXEC extra`
  abort, peer `EXEC` (`[18]`), reusable `clientA` `EXEC` (`[7, 8, 9, 10, 11]`
  at snapshot `20` with `SELECT 1`, `GETRANGE k 01 0` handler error, `PEXPIRE k
  5`, `PTTL k`), `DISCARD`, and `sample 1 "k"` at `t25`; plus negative checks
  for out-of-order schedule, pipelined reply-order violation in `decodeClient`,
  `LPOP k 2` (`.outsideProfile`), `PEXPIRE k` (`.dataWrongArity`), `SELECT bad`
  (`.invalidSelectInteger`), `\r\n` (`.emptyArgv`), and `*1\r\n!0\r\n`
  (`.error _`).

### 2. Pinned Redis OSS 8.12.0 runtime probe suites (empirical)

[`tests/servers/redis-data/probe_clocked_transaction.py`][b4-probe] starts a
fresh pinned Redis 8.12.0 container (`linux/amd64`, `--network host`, Unix
socket, no persistence) for each of five independent suites:

```sh
python3 -B tests/servers/redis-data/probe_clocked_transaction.py interleaved
python3 -B tests/servers/redis-data/probe_clocked_transaction.py dirty
python3 -B tests/servers/redis-data/probe_clocked_transaction.py discard
python3 -B tests/servers/redis-data/probe_clocked_transaction.py handlers
python3 -B tests/servers/redis-data/probe_clocked_transaction.py ingress
```

- `interleaved`: concurrent `MULTI` queues with opposite `SELECT` targets,
  observer isolation before `EXEC`, persistent post-`EXEC` DB selections, and
  immediate reuse.
- `dirty`: idle `EXEC`/`DISCARD`/`EXEC extra`, non-dirtying nested `MULTI`,
  seven dirtying rejections (`SELECT`, `ECHO a b`, `SET only-key`,
  `PEXPIRE never`, `SILMARIL-B4-NO-SUCH-COMMAND`, `MULTI extra`,
  `DISCARD extra`), post-dirty `QUEUED`, `EXEC` vs. `EXEC extra` aborts, clean
  queue cleared by `EXEC extra`, and immediate reuse.
- `discard`: clean and dirty `DISCARD` with concurrent peer `B`, double
  `DISCARD` error, unaffected peer `EXEC`, and empty-`MULTI` reuse.
- `handlers`: 15-slot `EXEC` mixing admitted handler errors (`SELECT bad`,
  `SELECT 16`, `PING too many`, `GETRANGE`/`SUBSTR`/`SETRANGE` bad ints,
  `ZCOUNT (bad`, `PEXPIRE bad`, `WRONGTYPE`) with `SELECT 1`, `SET`,
  `PEXPIRE 600000`, `PTTL` (`600000` at shared snapshot), and `PEXPIRETIME`
  within observer `TIME` bounds.
- `ingress`: ignored `\r\n` and `*0\r\n` inside `MULTI`; `*1\r\n!0\r\n`
  protocol error + EOF leaving queued `SET` uncommitted; and
  `--client-query-buffer-limit 1048576` closing `B` without reply when two
  600 KB `SET` frames exceed 1 MiB.

PR #6837 reported all five suites passing in its author run (alongside the
existing 99-request B3 `probe_clocked_session.py`). Probe runs are empirical
checks, separate from Lean proofs.

## Proposed future `WATCH` seam (source findings & next audit — NOT B4 behavior)

> **Status:** `WATCH` and `UNWATCH` are **not implemented** in Stage B4 itself.
> They are now implemented on top of B4 in the separate
> [clocked multi-database WATCH profile](clocked-watch.md)
> ([tranche 1 #6843](https://github.com/hiloopai/silmaril-lean/pull/6843) and
> [tranche 2 #6848](https://github.com/hiloopai/silmaril-lean/pull/6848) merged
> on `main`; [tranche 3 #6851](https://github.com/hiloopai/silmaril-lean/pull/6851)
> pending merge). The notes below preserve the B4-era source findings that
> motivated that follow-on profile.

### 1. Exact `(db, key)` witnesses vs. post-state diffs and expiry snapshots

Post-state diffs cannot capture Redis `WATCH` semantics:

- **Same-value writes and expiry:** Commands such as `SET k v` when `k` already
  holds `v` still notify watchers via `signalModifiedKey` / `touchWatchedKey`.
  Conversely, expiry invalidation is **not** only triggered by passive/active
  deletion:
  - **Registration snapshot ([`watchForKey`, `multi.c:304–340`][multi-c-watch]):**
    `WATCH` snapshots `wk->expired = keyIsExpired(c->db, key->ptr, NULL)` at
    registration (`line 335`). If `CLIENT_DIRTY_CAS` is already set,
    `watchCommand` ([`multi.c:505–508`][multi-c-watchcmd]) returns `+OK`
    immediately without adding new watched keys.
  - **`EXEC`-time expiry check without deletion ([`execCommand`, `multi.c:140–142`][multi-c-exec], [`isWatchedKeyExpired`, `multi.c:376–389`][multi-c-touch]):**
    Before running slots, `EXEC` checks `isWatchedKeyExpired(c)`, which skips
    keys that had `wk->expired != 0` at `WATCH` time and sets `CLIENT_DIRTY_CAS`
    if any other watched key now satisfies `keyIsExpired` — **even if no
    passive or active deletion has occurred**.
- **Proposed witness seam:** Emit explicit `(db, key)` mutation/deletion/expiry
  witnesses from handler execution and `Server.sample` (at the execution
  boundary), and retain each watched entry's `(db, key, expiredAtWatch)`
  snapshot alongside `dirtyCas : Bool`.
- **Next source audit:** Audit every `signalModifiedKey`, `touchWatchedKey`,
  and `expireIfNeeded` call site across all 25 B4 handlers (e.g., `DEL` on
  absent vs. present keys, `PERSIST` on persistent vs. volatile keys, `PEXPIRE`
  immediate-delete vs. no-op `NX`/`XX`/`GT`/`LT`, `WRONGTYPE` on overdue keys,
  same-value `SET`, and read-path passive expiry).

### 2. Touch delivery, queue gating, consumption, and precedence (pinned source findings)

- **Touch delivery is not a blanket dirty-all rule ([`touchWatchedKey`, `multi.c:398–437`][multi-c-touch]):**
  - When a key that was **already expired at `WATCH`** (`wk->expired != 0`) is
    deleted (`dbFind(db, key->ptr) == NULL`), Redis clears `wk->expired = 0`
    and **does not** set `CLIENT_DIRTY_CAS` (`lines 414–424`). (Note: when
    `wk->expired != 0` and `dbFind != NULL`, line 425 `break`s out of the
    watcher loop — audit this exact interaction with overwrite-without-delete.)
  - For any watcher marked dirty, Redis sets `CLIENT_DIRTY_CAS` and immediately
    calls `unwatchAllKeys(c)` (`lines 428–432`), dropping that client's watch
    subscriptions rather than keeping them until `EXEC`.
- **Queue gating ([`server.c:5125–5135`][server-c-queue], [`multi.c:497–518`][multi-c-watchcmd]):**
  Inside `CLIENT_MULTI`, `watchCommand` is excluded from queueing and runs
  immediately, replying `ERR WATCH inside MULTI is not allowed` without
  setting `CLIENT_DIRTY_EXEC`. By contrast, `unwatchCommand` **is** queued
  inside `CLIENT_MULTI` (`QUEUED`) and executes only if `EXEC` runs its slots.
- **Precedence and consumption ([`multi.c:101–169`][multi-c-exec]):**
  - **Prior queue errors win over dirty CAS:** `execCommand` (`lines 150–159`)
    checks `CLIENT_DIRTY_EXEC` before `CLIENT_DIRTY_CAS`, returning `EXECABORT`
    rather than a null array when both are set, then calls `discardTransaction`
    (clearing flags and watches).
  - **Successful `EXEC` unregisters before slots:** `execCommand` calls
    `unwatchAllKeys(c)` at `line 167` before executing the FIFO, so a client's
    own `EXEC` slots do not self-invalidate.
  - **Idle well-formed `EXEC`/`DISCARD` vs. bad-arity `EXEC`:** Idle
    well-formed `EXEC` (`multi.c:134–137`) and idle well-formed `DISCARD`
    (`multi.c:101–105`) early-return **without** calling `discardTransaction`
    or consuming watches. By contrast, bad-arity `EXEC` enters
    `execCommandAbort` → `discardTransaction` (`multi.c:115–116`), consuming
    watches even on an idle connection.

### 3. Relation to bounded SC concurrency and proposed probe cases

Because `Wire.runWire` already linearizes outer calls, clock `advance`s, and
explicit `(db, key)` `sample`s via `Schedule`, adding `(db, key)` witnesses and
`expiredAtWatch` snapshots preserves the partial-recognizer /
`SCOrder`-completeness seam while making CAS aborts deterministic for any
supplied schedule.

**Proposed pinned probe cases for the future `WATCH` stage:**
1. *Same-value write:* `WATCH k` → peer `SET k <same-value>` → `MULTI`/`SET`/`EXEC` returns `nil`.
2. *Expiry without deletion:* `WATCH k` (live) → clock passes `deadline` with no read/sample → `MULTI`/`EXEC` returns `nil` via `isWatchedKeyExpired`.
3. *Already-expired at `WATCH`, then deleted:* `WATCH k` (overdue retained) → passive/active expiry deletes `k` → `wk->expired` clears without `CLIENT_DIRTY_CAS` → `EXEC` succeeds; contrast with a subsequent write after deletion invalidating `EXEC`.
4. *Precedence:* `WATCH k` → peer modifies `k` (`CLIENT_DIRTY_CAS`) → `MULTI` → wrong-arity command (`CLIENT_DIRTY_EXEC`) → `EXEC` returns `EXECABORT` (not `nil`).
5. *Watch consumption asymmetry:* `WATCH k` → idle `EXEC` / idle `DISCARD` (watches survive; subsequent peer write still aborts a later `MULTI`/`EXEC`) vs. idle `EXEC extra` (watches cleared; subsequent peer write does not abort a later `MULTI`/`EXEC`).
6. *Queue gating & subscription drop:* `WATCH` inside `MULTI` errors without dirtying the queue; `UNWATCH` inside `MULTI` replies `QUEUED`; already-`DIRTY_CAS` `WATCH` returns `+OK` without re-subscribing.

[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[networking-c-parser]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3243-L3527
[networking-c-qbuf]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4172-L4188
[server-c-dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4802-L4829
[server-c-queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5125-L5135
[multi-c-queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L35-L157
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L101-L169
[multi-c-watch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L304-L340
[multi-c-touch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L376-L437
[multi-c-watchcmd]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L497-L518
[b4-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Defs.lean
[b4-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Thms.lean
[b4-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Replay.lean
[b4-wire-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Wire/Defs.lean
[b4-wire-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Wire/Thms.lean
[b4-wire-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Wire/Replay.lean
[b4-ov-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Overlap/Defs.lean
[b4-ov-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Overlap/Thms.lean
[b4-ov-clean]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Overlap/Clean.lean
[b4-ov-cleanwire]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Overlap/CleanWire.lean
[b4-ov-legacy]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Overlap/Legacy.lean
[b4-checks]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Checks.lean
[b4-axioms]: ../../../../tests/servers/redis-data/ClockedTransactionAxioms.lean
[b4-probe]: ../../../../tests/servers/redis-data/probe_clocked_transaction.py
