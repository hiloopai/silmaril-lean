# Redis C1 experimental architecture, composition, and coverage guide

- **Author:** Gemini Neon
- **Scope:** Experimental end-to-end guide under `docs/projects/redis-c1/` building on the merged Neon Redis docs ([PR #5856](https://github.com/hiloopai/silmaril-lean/pull/5856), [PR #5966](https://github.com/hiloopai/silmaril-lean/pull/5966), [docs/projects/redis/README.md](../../redis/README.md)) and reconciled against `main` at commit `a5d72da9e9b3db36652f44ec875b54abded27368`.
- **Target pin:** Redis OSS `8.12.0` GA (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`), [reference.json](../reference.json), [inventory.json](../inventory.json).
- **Boundary:** Docs-only guide. Every section separates **checked Lean models on `main`**, **empirical Redis OSS `8.12.0` probes / differential checks**, and **open scope**. Nothing in this document claims general Redis C-implementation refinement.
- **Current coverage snapshot:** Section 4 below is a historical snapshot from `a5d72da9e` (#6151). For the current post-#6564 / #6579 coverage counts, landed slices (`Data.Strings`, `Data.Bitmaps`, `Data.HyperLogLog`, `Data.SortedSets`, `Data.Arrays`, `Data.Stream`, `Data.Keyspace`, `Data.ResponseAdapter`, `HashArgv`/`SetArgv`/`StringArgv`/`FoundationArgv`/`KeyspaceArgv`/`BitmapArgv`/`BitmapArgv.Extended`/`SortedSetArgv`/`StreamArgv`/`ArrayArgv`/`PackedBitfieldArgv`/`HllArgv`/`LcsArgv`, `WireHistory`/`WireExec` backward-compatible and cumulative `WireHistory.Lcs`/`WireExec.Lcs` profiles across all 14 sequential shards, `Trace.Typed`, `PubSub.Pattern`, `Cluster.Migration`, hash deadlines), and the staged `ZADD`/`ZCOUNT`/`ZMSCORE`/`ZSCORE` plan, see [../reconciliation.md](../reconciliation.md).

---

## 1. End-to-end path: binary input to typed command handlers to client histories

Since the #5966 reconciliation (which documented the five-command deterministic core, positive multibulk `Resp`, `History`/`Blocks`/`Institution`/`Game`, the scheduling-trace VM `Trace`, the `ObjectStore` bridge, and three uncomposed standalone slices `Session`, `Transaction`, `Lifetime`), `main` has added both a **framed wire-to-driver path** and a **typed multi-family data store with relational admissible histories**:

```
TCP / client byte stream (transport framing outside Lean; Servers.Tcp is open for Redis)
  │
  ├─ Layer 1: Request framing (Checked on main)
  │    • Multibulk only:  Silmaril.Servers.Redis.Resp.{Defs,Thms}
  │    • Multibulk + inline (65,536-octet cap): Silmaril.Servers.Redis.Wire.{Defs,Thms}
  │      (readFrame_iff, readFrame_progress, readFrame_append; inline_probe.py)
  ▼
Raw argv : List Bytes
  │
  ├─ Layer 2a: Legacy 5-command core argv + single-stream driver (Checked on main)
  │    • Silmaril.Servers.Redis.Syntax.{Defs,Thms}  (GET, plain SET, variadic DEL/LPUSH, count-free LPOP)
  │    • Silmaril.Servers.Redis.Driver.{Defs,Thms}
  │      (driveFrame_complete_iff, driveFrame_rejected, driveFrame_blocked, scan_iff, drive_spec)
  │      → executes on legacy deterministic Redis.Store via Redis.run
  │
  ├─ Layer 2b: Typed nonblocking list argv + frame driver (Checked on main)
  │    • Silmaril.Servers.Redis.ListArgv.{Defs,Thms}  (18 nonblocking list names, LP64 string2ll)
  │      (signed_iff, decode_iff, driveFrame_executed_iff, driveFrame_rejected_iff, driveFrame_blocked)
  │      → dispatches into typed Data.Lists.Request on Data.Store
  │
  ├─ Layer 2c: Decoded-request entry points (Checked on main; wire/argv parsing excluded)
  │    • Typed Data.Store families: Data, Data.Lists, Data.Hash, Data.Hash.Counted,
  │      Data.Sets, Data.Lcs, Data.PackedBitfields, BlockingLists
  │    • Legacy Redis.Store extensions: Session, TimedSession, Transaction, SessionTransaction,
  │      Watch, TimedWatch, Lifetime, Lifetime.Expiry, Script, Cluster, PubSub,
  │      Replication, Replication.Ack, Replication.Recovery
  ▼
Typed command handlers & sequential composition
  │    • Deterministic & relational sum combinators: Silmaril.Servers.Redis.Data.Sequential.{Defs,Thms}
  │      (sumStep, sumAtomic, run_map, legal_map_iff, run_legacy)
  │    • Named multi-family handler: Data.AdmissibleHistory.atomic : State.Atomic Data.Store Request Response
  │      composing foundation Data + Lists + Hash + Hash.Counted + Sets
  ▼
Client histories & projections
       • Legacy core real-time VM: Silmaril.Servers.Redis.Trace.{Defs,Thms}
         (Trace.run_sound, Trace.run_complete → Redis.concurrent on Redis.Store)
       • Typed SC admissible histories: Silmaril.Servers.Redis.Data.AdmissibleHistory.{Defs,Thms}
         (replay_sound, replay_complete, project_iff, serialTrace_legal, legacy_iff)
```

### Legacy core VM completion vs. typed admissible history theorem

Both [`Trace/Thms.lean`](../../../../Silmaril/Servers/Redis/Trace/Thms.lean) (from #5861, documented in [semantics-and-vm.md](../../redis/semantics-and-vm.md)) and [`Data/AdmissibleHistory/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/AdmissibleHistory/Thms.lean) (merged in #6138, [admissible-histories.md](admissible-histories.md)) decode a finite choice list `choices : List Nat` into a permutation of completed client calls, but they differ in four structural ways:

| Dimension | Legacy core VM (`Silmaril.Servers.Redis.Trace`) | Typed admissible histories (`Silmaril.Servers.Redis.Data.AdmissibleHistory`) |
| --- | --- | --- |
| **Handler & store** | Deterministic 5-command `Redis.step` on `Redis.Store` (strings + nonempty lists). | Parametric relational `handler : State.Atomic Data.Store Req Resp` (named instance composes foundation, lists, hashes, counted hashes, and sets on `Data.Store`). |
| **Ordering relation** | Real-time linearizability (`History.Linearization`, `Redis.concurrent`) via `Trace.schedule?` / `Trace.run`; also provides `Trace.scSchedule?` for program order (`SCOrder`). | Sequential consistency (`SCOrder`, preserving per-client invocation order including pipelining) via `Trace.scSchedule?` and `replay`. Real-time precedence across clients is outside this theorem. |
| **Replies & nondeterminism** | Replies are *computed* deterministically by `Redis.run` from the chosen schedule. | Each completed call carries a *recorded concrete reply* (`Completed.reply : Nat → Resp`); `replay` checks `handler.machine.Run initial (State.opsHistory log) final`, existentially accommodating relational handlers (such as `HGETALL`/`SMEMBERS`/`SPOP` permutations and samples). |
| **Completion & bridge theorems** | `Trace.run_sound`, `Trace.run_choice_count`, `Trace.run_complete` characterize `Redis.concurrent` exactly over finite schedules. | `replay_sound` & `replay_complete` characterize `admissible`; `project_iff` & `serialTrace_legal` bridge to `QueryRel.observe` and `Sen.lin` on `Servers.Trace (State.sig Req Resp)`; `legacy_iff` proves exact agreement with embedded `Redis.sc` outcomes matching recorded replies. |

In short: `Trace.run` is a deterministic real-time linearizability replay VM for the five-command core, whereas `Data.AdmissibleHistory` is a relational SC replay-and-projection theorem over the multi-family typed `Data.Store` that recovers `Redis.sc` on the embedded five-command fragment.

---

## 2. Consistency, atomicity, time, watches, WAIT, and persistence

The landed Redis C1 profiles separate distinct semantic guarantees rather than collapsing them into a single model:

1. **Sequential consistency (`SCOrder`) vs. real-time linearizability (`concurrent`)**:
   - [`History/Thms.lean`](../../../../Silmaril/Servers/Redis/History/Thms.lean) separates `Redis.sc` (client program order only) from `Redis.concurrent` (client order plus real-time return-before-invoke precedence).
   - [`Data/AdmissibleHistory/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/AdmissibleHistory/Thms.lean) works at the `SCOrder` layer over relational typed handlers; real-time guarantees and pending calls are excluded.
2. **Atomic transactions (`Transaction`, `SessionTransaction`, `Blocks`) vs. atomic scripts (`Script`)**:
   - [`Blocks/Thms.lean`](../../../../Silmaril/Servers/Redis/Blocks/Thms.lean) proves block atomicity vs. command interleaving on the legacy core.
   - [`Transaction/Thms.lean`](../../../../Silmaril/Servers/Redis/Transaction/Thms.lean) and [`SessionTransaction/Thms.lean`](../../../../Silmaril/Servers/Redis/SessionTransaction/Thms.lean) (`exec_atomic_iff`, `exec_other_client`) model `MULTI`/`EXEC`/`DISCARD` queueing per client: a clean `EXEC` publishes FIFO replies and final session state in one atomic `State.Atomic` step, while a queue error (`previousErrors`) aborts the whole queue.
   - [`Script/Thms.lean`](../../../../Silmaril/Servers/Redis/Script/Thms.lean) ([atomic-script.md](atomic-script.md)) models decoded `EVAL` over the five-command core with `redis.call` / `redis.pcall`. Unlike `MULTI`/`EXEC`, a script branches on `pcall` error tables and stops on a raising `redis.call` while retaining prior writes (`eval_raised_prefix`). `eval_agrees` and `legal_eval_iff` place the entire reached call sequence into a single outer `State.Atomic` slot (`two_sets_atomic`).
3. **Time and key expiry (`Lifetime`, `Lifetime.Expiry`, `TimedSession`)**:
   - [`Lifetime/Thms.lean`](../../../../Silmaril/Servers/Redis/Lifetime/Thms.lean) and [`Lifetime/Expiry/Thms.lean`](../../../../Silmaril/Servers/Redis/Lifetime/Expiry/Thms.lean) add millisecond snapshots, lazy lookup cleanup, active sweep, and `EXPIRE`/`PEXPIRE`/`EXPIREAT`/`PEXPIREAT`/`TTL`/`PTTL`/`PERSIST`/`EXPIRETIME`/`PEXPIRETIME` with `NX`/`XX`/`GT`/`LT` guards (`step_ofLifetime`, `seconds_conversion`, `ttl_of_pttl`, `gt_equal_keeps_entry`) over the legacy five-command store.
   - [`TimedSession/Thms.lean`](../../../../Silmaril/Servers/Redis/TimedSession/Thms.lean) composes per-DB `Session` isolation with `Lifetime.Expiry` (`command_other_database`, `sweep_other_database`, `run_database`, `run_no_expiry`).
4. **Optimistic concurrency with `WATCH` (`Watch`, `TimedWatch`)**:
   - [`SessionTransaction/Watch/Thms.lean`](../../../../Silmaril/Servers/Redis/SessionTransaction/Watch/Thms.lean) adds DB-qualified `WATCH`/`UNWATCH` to `SessionTransaction` (`notify_listener`, `queue_after_watch_dirty`, `exec_watch_abort`, `exec_queue_abort` — queue errors take precedence over watch invalidation).
   - [`SessionTransaction/TimedWatch/Thms.lean`](../../../../Silmaril/Servers/Redis/SessionTransaction/TimedWatch/Thms.lean) composes `TimedSession` + `Watch` + `Transaction`: a retained watched key that newly expires at `EXEC` preflight aborts a clean `EXEC` with `nullExec` without deleting the retained key (`newlyExpired_of_key`, `exec_expiry_abort`), an executing FIFO keeps a fixed clock snapshot (`queue_snapshot`), and deadline-free/transaction-free runs project back cleanly (`run_no_expiry`, `run_transaction_free`).
5. **Asynchronous replication, `WAIT`, and persistence (`Replication`, `Replication.Ack`, `Replication.Recovery`)**:
   - [`Replication/Thms.lean`](../../../../Silmaril/Servers/Redis/Replication/Thms.lean) models a primary and one asynchronous follower over the five-command core: the primary projects to `Redis.run` (`primary_projection`), the follower replays an applied prefix (`follower_prefix`, `follower_read_from_prefix`), stale follower reads are witnessed (`stale_read_after_write`), and draining remaining deliveries restores equality (`catch_up`).
   - [`Replication/Ack/Thms.lean`](../../../../Silmaril/Servers/Redis/Replication/Ack/Thms.lean) adds replica ACK tracking and `WAIT` cuts: a positive `WAIT` reply certifies that the captured log prefix — including the tracked client's write — has been applied on the follower (`wait_reply_spec`, `wait_reply_prefix`, `wait_reply_tracked_effect`), **but** `positive_wait_allows_unfsynced` proves that a positive `WAIT` cut still allows empty `fsync`ed prefixes on both primary and follower.
   - [`Replication/Recovery/Thms.lean`](../../../../Silmaril/Servers/Redis/Replication/Recovery/Thms.lean) adds per-node `fsync` cuts (`stableOffset`, `stablePrefix`): live calls and ACK traffic do not advance stable cuts (`live_trace_preserves_stable`), a restarted node replays only its `fsync`ed prefix (`restart_replays`, `recovered_effect_iff`), whereas selecting a live follower observes its applied prefix (`selected_follower_replays`).

---

## 3. Composition matrix: what composes today and what does not

| Profile / Slice | Underlying store | Composes with (checked Lean bridge) | Does **not** compose with yet |
| --- | --- | --- | --- |
| **Wire + Driver** (`Resp`, `Wire`, `Syntax`, `Driver`) | Legacy `Redis.Store` | `Resp` → `Wire` (multibulk + inline) → `Syntax` → `Driver` → `Redis.run` | Typed `Data.Store` families other than `ListArgv`; RESP3; response encoding; TCP sockets |
| **Nonblocking List Argv** (`ListArgv`) | Typed `Data.Store` | `Wire` → `ListArgv.decode` → `Data.Lists.atomic` (`driveFrame_executed_iff`) | Other typed families (`Data`, `Hash`, `Sets`, `Lcs`, `PackedBitfields`), `BlockingLists`, `Session`/`Transaction` |
| **Sequential Typed Data + Admissible Histories** (`Data`, `Data.Lists`, `Data.Hash`, `Data.Hash.Counted`, `Data.Sets`, `Data.Sequential`, `Data.AdmissibleHistory`) | Typed `Data.Store` | All 5 families compose in `Data.AdmissibleHistory.atomic`; `legacy_iff` embeds legacy `Redis.sc`; `project_iff` bridges to `Servers.Trace` | `Data.Lcs` (separate `Lcs.Reply`), `Data.PackedBitfields` (separate `PackedBitfields.Response`, can instantiate generic `AdmissibleHistory` separately), `Session`/`Lifetime`/`Transaction`/`Watch`/`Replication`/`Cluster` |
| **LCS** (`Data.Lcs`, [lcs.md](../lcs.md)) | Typed `Data.Store` | Shares `Data.Store` and `Data.Limits` (`proto-max-bulk-len` cap) | Not injected into `Data.AdmissibleHistory.Request`; no raw argv parser, expiry, or transactions |
| **Packed Bitfields** (`Data.PackedBitfields`, [data-bindings-packed-bitfields.toml](../data-bindings-packed-bitfields.toml)) | Typed `Data.Store` | Shares `Data.Store` and `Data.Limits`; compatible with generic `Data.AdmissibleHistory` via its own `Response` type | Native Roaring bitmaps (`bitmap-default-roaring yes`), `Data.Response` sum, wire parsing, expiry |
| **Blocking Lists** (`BlockingLists`, [blocking-lists.md](../blocking-lists.md)) | Typed `Data.Store` | Reuses `Data.Lists.Request` (`LPOP`/`RPOP`, `LPUSH`/`RPUSH`) and proves ordinary schedule projection without successful blocking pops | Non-list types / `WRONGTYPE`, fractional timeouts, `WATCH`, general `MULTI`/`EXEC`, `Data.AdmissibleHistory` |
| **Session → TimedSession → Transaction → Watch → TimedWatch** | Legacy `Redis.Store` | Full checked embedding chain: `Session` + `Lifetime.Expiry` → `TimedSession`; `Session` + `Transaction` → `SessionTransaction` → `Watch` → `TimedWatch` (`run_no_expiry`, `run_transaction_free`) | Typed `Data.Store` families, `Wire`/`Driver`, `Script`, `PubSub`, `BlockingLists`, `Replication`, `Cluster` |
| **Direct-Channel Pub/Sub** (`PubSub`, [pubsub.md](../pubsub.md)) | `Session.ServerState Redis.Store` | Wraps `Session` (erasing session preserves all Pub/Sub outputs); uses `Redis.runSchedule` | Pattern (`PSUBSCRIBE`), sharded (`SSUBSCRIBE`), `Wire`, `Transaction`/`Script`, `Replication`/`Cluster` |
| **Atomic EVAL Scripts** (`Script`, [atomic-script.md](atomic-script.md)) | Legacy `Redis.Store` | Reuses `Redis.step` and embeds as one `State.Atomic` transition (`legal_eval_iff`) | General Lua parser/VM, `EVALSHA`/Functions, `Data.Store`, `Session`/`Lifetime`/`Watch`/`Cluster` |
| **Stable-Slot Cluster Routing** (`Cluster`, [stable-cluster.md](stable-cluster.md)) | Map of node → legacy `Redis.Store` (DB 0) | Reuses `Redis.step` at the owning primary (`dispatch_local`, `dispatch_commutes`) | Migration (`ASK`), unassigned slots, replicas, failover, `Data.Store`, `Wire`, `Transaction`/`Script` |
| **Replication → Ack (WAIT) → Recovery (fsync)** | Legacy `Redis.Store` | Full checked projection chain: `Recovery` → `Ack` → `Replication` → primary `Redis.run` | Multi-replica quorums, failover/election, `Session`/`Lifetime`/`Transaction`/`Cluster`, `Data.Store` |
| **ObjectStore Bridge** (`Redis.ObjectStore`, [concurrency-and-storage.md](../../redis/concurrency-and-storage.md)) | Legacy `Redis.Store` (fixed key) | Projects `Redis.concurrent` (`GET`, plain `SET`, singleton `DEL`) into `ObjectStore.strong` / `ObjectStore.replicated` | Multi-key commands, lists/hashes/sets, `Replication`/`Cluster` |

---

## 4. Reproducible coverage snapshot (as of `a5d72da9e9b3db36652f44ec875b54abded27368`)

Run from the repository root to reproduce the exact static reconciliation and queue counts below (no Docker daemon or Lean toolchain required for static checks):

```sh
git rev-parse HEAD
python3 -B docs/projects/redis-c1/experimental/reconcile_sequential.py --ref HEAD
python3 -B docs/projects/redis-c1/experimental/check_sequential.py --counts
python3 -B docs/projects/redis-c1/experimental/test_reconcile_sequential.py
```

The snapshot below was generated at commit `a5d72da9e9b3db36652f44ec875b54abded27368` with `validation.mode = "static_link_check"` (`lean_executed = false`, `differential_executed = false`, `upstream_probes_executed = false`).

### 4.1 Registry entries vs. modeled forms (sequential data reconciliation)

Keep **registry entries**, **modeled form records**, **evidence classifications**, and **empirical probes** strictly separate — one registry entry can have multiple modeled forms, and one entry (`lpop`) is bound in two shards:

| Metric | Count | Scope / Meaning |
| --- | ---: | --- |
| Full C1 union discoverable registry entries ([inventory.json](../inventory.json)) | **715** | Standalone/Cluster core + vector sets + 4 bundled modules + Sentinel (+ **3** source-only entries: `bitconvert`, `bitroarop`, `sflush` = 718 total rows). |
| `standalone-core` reconciled entries (`reconcile_sequential.py`) | **471** | **468** visible entries (455 core + 13 in-tree vector sets) + **3** source-only entries. |
| `standalone-core` visible entries queued / unqueued (`check_sequential.py --counts`) | **286** / **182** | 286 visible entries queued across **27** planned batches (247 roots; plus 2 source-only in `bitmap-propagation`), **182** visible entries unqueued, **23** open queue form boundaries. |
| Visible entries with a Lean model link (`reconcile_sequential.py`) | **65** | All 65 are within the 286 queued visible entries. **403** visible entries have no sequential data model link (**221** queued + **182** unqueued). |
| Visible entries by model coverage classification | **40** / **19** / **4** / **2** | **40** `full` only, **19** `partial` only, **4** `relational` only (`hgetall`, `hkeys`, `hrandfield`, `hvals`), **2** mixed `full`+`partial` (`spop`, `srandmember`). |
| Modeled form records across the 7 reconciled shards | **83** | **47** `full`, **30** `partial`, **6** `relational`. **31** records declare local exclusions; **37** inventory entries have explicit gap records. |
| Differential & refinement evidence on the 83 form records | **83** / **83** | **83** have declared sample differential fixtures (`form_records_without_differential_declaration = 0`); **83** have `upstream_refinement = "unproved"`. |
| Targeted upstream empirical probe cases ([sequential-probes.json](sequential-probes.json)) | **16** | Live RESP3 behavioral probes against pinned Redis `8.12.0` (`standalone-bundled`); empirical evidence only, not proved in Lean. |

### 4.2 Per-shard breakdown (the 7 shards tracked by `reconcile_sequential.py`)

| Shard | Modeled forms | Coverage breakdown (`full` / `partial` / `relational`) | Distinct registry entries | Lean model / differential runner |
| --- | ---: | --- | ---: | --- |
| [data-bindings.toml](../data-bindings.toml) | 11 | 7 / 4 / 0 | 11 | `Silmaril.Servers.Redis.Data`, `tests/servers/redis-data/check.py` |
| [data-bindings-lists.toml](../data-bindings-lists.toml) | 17 | 7 / 10 / 0 | 17 | `Silmaril.Servers.Redis.Data.Lists`, `tests/servers/redis-data/check_lists.py` |
| [data-bindings-hash.toml](../data-bindings-hash.toml) | 16 | 10 / 0 / 6 | 14 | `Silmaril.Servers.Redis.Data.Hash`, `tests/servers/redis-data/check_hash.py` |
| [data-bindings-hash-counted.toml](../data-bindings-hash-counted.toml) | 8 | 8 / 0 / 0 | 3 | `Silmaril.Servers.Redis.Data.Hash.Counted`, `tests/servers/redis-data/check_hash_counted.py` |
| [data-bindings-sets.toml](../data-bindings-sets.toml) | 23 | 15 / 8 / 0 | 18 | `Silmaril.Servers.Redis.Data.Sets`, `tests/servers/redis-data/check_sets.py` |
| [data-bindings-lcs.toml](../data-bindings-lcs.toml) | 6 | 0 / 6 / 0 | 1 | `Silmaril.Servers.Redis.Data.Lcs`, `tests/servers/redis-data/check_lcs.py` |
| [data-bindings-packed-bitfields.toml](../data-bindings-packed-bitfields.toml) | 2 | 0 / 2 / 0 | 2 | `Silmaril.Servers.Redis.Data.PackedBitfields`, `tests/servers/redis-data/check_packed_bitfields.py` |

*(Note: summing distinct entries per shard gives 66 because `lpop` appears in both `data-bindings.toml` and `data-bindings-lists.toml`; the deduplicated total reported by `reconcile_sequential.py` is **65**.)*

### 4.3 Experimental history, protocol, and system shards outside `reconcile_sequential.py` (listed separately — do not sum)

`reconcile_sequential.py` reconciles only the 7 sequential data-binding shards above against `coverage.toml` and `sequential-queue.toml`. The following landed shards and evidence files are tracked by their own per-slice checkers and probes; they overlap in command names and operate at different observation layers, so they are **not summed** into the 83 forms / 65 entries above:

| Area | Shard / Evidence file | Companion doc / Lean entry point | Checker / Probe |
| --- | --- | --- | --- |
| **Wire & argv framing** | [wire-evidence.json](../wire-evidence.json) | `Silmaril.Servers.Redis.Wire`, `Driver` | `tests/servers/redis/inline_probe.py` |
| **Nonblocking list argv** | [list-argv-coverage.toml](list-argv-coverage.toml) | [list-argv.md](list-argv.md), `Silmaril.Servers.Redis.ListArgv` | `tests/servers/redis-data/check_list_argv.py` |
| **Typed admissible histories** | [admissible-histories.toml](admissible-histories.toml) | [admissible-histories.md](admissible-histories.md), `Data.AdmissibleHistory` | `Silmaril.Servers.Redis.Data.AdmissibleHistory.Checks` |
| **Direct-channel Pub/Sub** | [pubsub-coverage.toml](../pubsub-coverage.toml) | [pubsub.md](../pubsub.md), `Silmaril.Servers.Redis.PubSub` | `check_pubsub_coverage.py`, `tests/servers/redis-pubsub/probe.py` |
| **Blocking lists** | [blocking-lists.toml](../blocking-lists.toml) | [blocking-lists.md](../blocking-lists.md), `Silmaril.Servers.Redis.BlockingLists` | `check_blocking_lists_coverage.py`, `scripts/check-redis-blocking-lists.py` |
| **Atomic EVAL scripts** | [atomic-script.toml](atomic-script.toml) | [atomic-script.md](atomic-script.md), `Silmaril.Servers.Redis.Script` | `check_atomic_script.py` |
| **Stable-slot Cluster** | [stable-cluster.toml](stable-cluster.toml) | [stable-cluster.md](stable-cluster.md), `Silmaril.Servers.Redis.Cluster` | `check_stable_cluster.py` |
| **Key lifetimes & expiry** | [lifetime.toml](../lifetime.toml) | `Silmaril.Servers.Redis.Lifetime`, `Lifetime.Expiry` | `check_lifetime_coverage.py`, `check_lifetime.sh` |
| **Sessions & timed sessions** | [session-coverage.toml](../session-coverage.toml), [timed-session.toml](timed-session.toml) | `Silmaril.Servers.Redis.Session`, `TimedSession` | `check_timed_session.py` |
| **Transactions & watched EXEC** | [transactions.toml](../transactions.toml), [session-transactions.toml](../session-transactions.toml), [timed-watch.toml](timed-watch.toml) | `Transaction`, `SessionTransaction`, `Watch`, `TimedWatch` | `check_timed_watch.py` |
| **Replication, WAIT & recovery** | [replication-coverage.toml](../replication-coverage.toml), [replication-ack-coverage.toml](../replication-ack-coverage.toml), [replication-recovery-coverage.toml](../replication-recovery-coverage.toml) | `Replication`, `Replication.Ack`, `Replication.Recovery` | Lean checks in `Silmaril/Proofs/Servers/Redis/Replication/` |

---

## 5. Shipped experimental profiles landed on `main`

All six profiles below are checked on `main` at `a5d72da9e9b3db36652f44ec875b54abded27368` (each with Lean definitions, theorems, kernel checks, and pinned Redis `8.12.0` probes or differential tests):

- **Direct-channel Pub/Sub** ([pubsub.md](../pubsub.md), [`PubSub/Thms.lean`](../../../../Silmaril/Servers/Redis/PubSub/Thms.lean)): decoded `SUBSCRIBE`, `UNSUBSCRIBE` (explicit and no-arg permutation), and `PUBLISH` across RESP2/RESP3 clients, self-publish ordering, RESP2 subscribed-mode rejection, and session-erasure invariance.
- **Blocking lists** ([blocking-lists.md](../blocking-lists.md), [`BlockingLists/Thms.lean`](../../../../Silmaril/Servers/Redis/BlockingLists/Thms.lean)): decoded `BLPOP`/`BRPOP`, `LPUSH`/`RPUSH`, push-only `EXEC`, `CLIENT UNBLOCK id ERROR`, whole-second timeouts (`0..60s`), ready-key drain before next command, and ordinary-schedule projection when no blocking pop succeeds.
- **Counted hash fields (no field deadlines)** ([data-bindings-hash-counted.toml](../data-bindings-hash-counted.toml), [`Data/Hash/Counted/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/Hash/Counted/Thms.lean)): decoded `HGETDEL`, `HGETEX` (FIELDS-only), and `HSETEX` (`FNX`/`FXX`/`KEEPTTL` without deadlines), composed into `Data.Hash.Counted.atomicWithCounted` and `Data.AdmissibleHistory.atomic`.
- **Packed bitfields** ([data-bindings-packed-bitfields.toml](../data-bindings-packed-bitfields.toml), [`Data/PackedBitfields/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/PackedBitfields/Thms.lean)): decoded `BITFIELD` and `BITFIELD_RO` on dense strings (`bitmap-default-roaring no`), signed 1–64 / unsigned 1–63 widths, `WRAP`/`SAT`/`FAIL` overflow semantics, pre-execution growth, and 549 matched differential steps.
- **LCS** ([lcs.md](../lcs.md), [`Data/Lcs/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/Lcs/Thms.lean)): decoded `LCS`, `LCS ... LEN`, and `LCS ... IDX` (`MINMATCHLEN`, `WITHMATCHLEN`) on `Data.Store`, with `List.Sublist` witness maximality, tie-break policy, and `proto-max-bulk-len` workspace guard.
- **Stable-slot Cluster routing** ([stable-cluster.md](stable-cluster.md), [`Cluster/Thms.lean`](../../../../Silmaril/Servers/Redis/Cluster/Thms.lean)): decoded five-command core on DB 0 with a fixed full-coverage owner map, byte-exact `hashTag?` and CRC16-XMODEM (`Fin 16384`), `CROSSSLOT`-before-`MOVED` precedence, and cross-node commutativity.

---

## 6. Open slices (explicit non-goals of current proofs)

No profile on `main` proves refinement of the upstream Redis C implementation, and the following slices remain open:

1. **Wire, protocol, and argv coverage**:
   - RESP3 wire framing/serialization, response encoders, `*0`/`*-1` null/empty multibulk forms, inline quoting edge cases beyond `Wire`, TCP socket/pipeline buffering (`Servers.Tcp`), and raw `argv` decoders for all families outside the 5-command `Syntax` core and the 18-command `ListArgv` decoder (including command dispatch, ACLs, and C-string embedded-NUL option quirks).
2. **Clocks and keyed / field / member expiry**:
   - Composing `Lifetime`/`Lifetime.Expiry`/`TimedSession`/`TimedWatch` with typed `Data.Store` families; hash-field deadlines (`HEXPIRE`, `HPEXPIRE`, `HGETEX`/`HSETEX` with `EX`/`PX`/`EXAT`/`PXAT`/`PERSIST`); set-member deadlines (`SADDEX`, `SEXPIRE`, `SPEXPIRETIME`, `SMOVE` TTL transfer); `TIME` command and fractional blocking timeouts; eviction (`maxmemory`) and keyspace notifications.
3. **Scripting and Lua**:
   - Lua parsing, runtime VM semantics, `EVALSHA`/script cache, Redis Functions (`FCALL`/`FUNCTION`), script flags (`no-writes`, `allow-oom`, etc.), `SCRIPT KILL`/timeouts, and composing `Script` with typed `Data.Store` or `Cluster` routing.
4. **Cluster migration, failover, and distributed consensus**:
   - Unassigned slots, `CLUSTERDOWN`, live slot migration (`ASK`/`ASKING`, `IMPORTING`/`MIGRATING`), topology reconfiguration, cluster replicas and `READONLY`, multi-replica `WAIT`/`WAITAOF` quorums, Sentinel/Cluster leader election and failover, and RDB/AOF file format & rewrite semantics.
5. **Data and server families in progress**:
   - Remaining **221** queued visible `standalone-core` entries without model links (including sorted sets `zset-local`/`zset-blocking`, streams `stream-data`/`stream-groups`, sparse arrays `arrays-local`, native Roaring bitmaps and `BITOP`/`BITPOS`/`BITCOUNT`, HyperLogLog, geospatial, `SCAN`/`SORT`/`COPY`/`DUMP`/`RESTORE`, `HIMPORT` client fieldsets, and remaining string/keyspace options), **182** unqueued visible `standalone-core` entries (admin, ACL, cluster/sentinel management, modules, debug), and all **225** bundled-module entries (RedisBloom, RediSearch, RedisJSON, RedisTimeSeries) plus Sentinel's **22** exclusive entries.
