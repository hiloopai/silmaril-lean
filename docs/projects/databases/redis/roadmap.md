# Staged coverage plan, sources, and reconciliation status

This document reconciles the staged Redis formalization roadmap (#5856) with the PRs merged on `main` (#5848, #5852, #5861, #5894, #5910, #5847, #5902; plus separate standalone C1 slices #5919, #5936, #5946), pins the first-party and scholarly sources, and records what remains **open scope**.

---

## 1. Staged coverage plan

Each stage separates **Checked on `main`** and **Open scope / Planned**.

### Stage 0: Core slice bootstrap

**Status:** **Partially landed on `main`** (#5848, #5852, #5861, #5894, #5910).

- **Checked on `main`:**
  - **C1 reference inventory (#5852):** Pinned Redis OSS `8.12.0` GA (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`), 715 discoverable entries across 5 profiles (+ 3 source-only entries), and 6-batch ledger in [`docs/projects/redis-c1/`](../../redis-c1/README.md).
  - **Core semantics & data model (#5848):** Binary-safe `Store := Key → Option Value` with `Value.string` and nonempty `Value.list`, atomic `step`/`atomic`, `GET`, plain `SET`, variadic `DEL`/`LPUSH`, count-free `LPOP`, `error_preserves_store`, `run_legal`, `run_occurrences`, `run_append`, `Outcomes` (`QueryRel`) complete lattice, `stringKV`/`lists` fragments (with checked strict-inclusion mixed witness), and abstract single-key byte `Kv` embedding (`Kv.step_agrees`, `Kv.run_agrees`).
  - **Checked argv grammar & multibulk wire grammar (#5848, #5894):** `Syntax.parse_iff` (ASCII case-folded command name, binary args) and `Resp.{readFrame_iff, readFrame_append, parseFrame_iff, parseRequest_iff}` (positive multibulk frames, canonical nonnegative decimals, `INT_MAX` / 512 MiB caps, `.incomplete` vs `.invalid`).
  - **Histories, SC, blocks, server room, and serial game (#5910):** `concurrent_le_sc`, `sc_without_real_time`, `blockAtomic_le_interleaved`, `interleaved_not_blockAtomic`, `machine_run_iff`, `model_logTrace_iff`, `retBeforeCall_iff`, `concurrent_state_linearizable`, `sc_state_serializable`, `state_linearizable_without_client_order`, `room_sat_lin`, and `Game.{lts_denotes_strategy, completed_run_iff, toTrace_logPlay, run_play_model, concurrent_play}`.
  - **Scheduling-trace VM (#5861, merged at `854ef5e91617ced09d10318c054e193c635c4803`, green PR CI `46388148332`):** `Trace.schedule?`, `Trace.run`, `Trace.run_sound`, `Trace.run_choice_count`, `Trace.run_complete`, and runnable [`tools/redis-trace/Demo.lean`](../../../../tools/redis-trace/Demo.lean).
- **Remaining Stage 0 open scope:**
  - Additional core-integrated baseline commands (`EXISTS`, `TYPE`, `INCR`, `DECR`, `INCRBY`, `MGET`, `MSET`; note `PING`/`ECHO` exist in the separate `Session` slice #5919) and `SET` flags (`NX`/`XX`/`GET`).
  - RESP2 response wire encoders and concrete finite store (`BytesMap`) projection.

### Stage 1: Core Redis data structures and nondeterminism

**Status:** **Planned / Open scope** (nonempty `Value.list` with `LPUSH`/`LPOP` and structural empty-list deletion already landed in Stage 0 via #5848).

- **Open scope:**
  - Remaining List operations (`RPUSH`, `RPOP`, counted `LPOP`, `LLEN`, `LRANGE`, `LINDEX`), **Sets** (`SADD`, `SREM`, `SISMEMBER`, `SCARD`, `SMEMBERS`, `SPOP`, `SRANDMEMBER`), **Hashes** (`HSET`, `HGET`, `HDEL`, `HEXISTS`, `HLEN`, `HGETALL`, `HKEYS`, `HVALS`), **Sorted Sets** (`ZADD`, `ZREM`, `ZSCORE`, `ZCARD`, `ZRANGE`, `ZINCRBY`), plus `RENAME`, `KEYS`, `RANDOMKEY`.
  - Inline command framing (`processInlineBuffer`) and nonpositive multibulk no-command frames (`*0`, `*-1`).
  - Choice-trace VM witnesses (`pickBytes`, `permOrder`) for command-internal nondeterminism without enumerating keys or set permutations.
  - Note: Separate standalone C1 slices **#5919** (`Session`), **#5936** (`Transaction`), and **#5946** (`Lifetime`) have landed independently on `main` (listed under Stage 2 without claiming cross-layer integration); additional C1 string/collection slices remain open scope.

### Stage 2: Expiry, transactions, pipelining, and multi-connection server transport

**Status:** **Partially landed as separate standalone slices / Open scope for integration** (core `Servers.room` and single-client pipelined history theorems landed in #5910; separate standalone slices landed in #5919 `Session`, #5936 `Transaction`, and #5946 `Lifetime` without integration into `Resp`, `Trace`, `Institution`, `Game`, or `ObjectStore`).

- **Open scope:**
  - Integrated key/field/member expiry (`EXPIRE`, `PEXPIRE`, `EXPIREAT`, `PEXPIREAT`, `TTL`, `PTTL`, `PERSIST`, `SET ... EX/PX/EXAT/PXAT/KEEPTTL`) with clock-tick witnesses across the concurrent/VM layers (building beyond the separate millisecond-snapshot slice #5946).
  - Integrated connection-scoped state (`SELECT` logical DBs, `MULTI`/`EXEC`/`DISCARD`, and `WATCH`/`UNWATCH` optimistic CAS; building beyond separate standalone slices #5919 and #5936).
  - Per-connection `Machine.pipeServer` and `Servers.Tcp` RESP stream transport preserving client identities across pipelined calls (closing the client-identity drop documented in `state_linearizable_without_client_order`).

### Stage 3: RESP3, streaming framing, Pub/Sub, and interactive games

**Status:** **Planned / Open scope**.

- **Open scope:**
  - RESP3 wire codec (`_`, `#`, `,`, `(`, `!`, `=`, `%`, `|`, `~`, `>`, streamed aggregates) and `HELLO 2` / `HELLO 3` negotiation with dual RESP2/RESP3 reply projections.
  - Blocking commands (`BLPOP`, `BRPOP`) and Pub/Sub (`SUBSCRIBE`, `UNSUBSCRIBE`, `PUBLISH`) via `Games.GInst` / `DGInst` with non-empty lower host effects (`E ≠ Games.Sig.empty`).
  - Weak `SCAN` cursor contract and chunk-boundary streaming acceptors (`Silmaril.Semantics.{Streams,Acceptors}`).

### Stage 4: Replication, eventual consistency, and object-storage comparison

**Status:** **Partially landed on `main`** (#5847, #5902).

- **Checked on `main`:**
  - **Single-key object consistency & conditional convergence (#5847):** `ObjectStore.strong` vs provider-neutral `ObjectStore.replicated`, `strong_linearizable`, `strong_refines_replicated`, stale-read separation (`stale_replicated`, `stale_not_linearizable`, `stale_not_strong`), and conditional convergence (`ReplicaRun.converges`, `ConvergesAfter.get_response`, `convergent_continuation`).
  - **Fixed-key Redis bridge (#5902):** `Redis.ObjectStoreBridge` (`GET`, plain `SET`, singleton `DEL` with `DEL` acknowledgement collapse, `step_agrees`, `run_agrees`, `linearizable_of_concurrent`, `strong_of_concurrent`, `replicated_of_concurrent`, `stale_replicated`, `stale_not_strong`, `stale_not_observed`), plus `State.closed_hists_of_linearizable`.
- **Remaining Stage 4 open scope:**
  - Redis asynchronous replication (`REPLICAOF`, offset stream, `WAIT` acknowledgement semantics, and failover write-loss counterexample).
  - Multi-key / `LIST` / versioned / conditional (`If-Match`/`If-None-Match`) object-store models and cross-key atomicity separation between Redis multi-key operations and single-key object stores.
  - Bridge from `ObjectStore.Progress.ReplicaRun` to `Silmaril.Servers.Live` (`ITrace`/`ISen`) and `Silmaril.Logic.Temporal.LTL`.

### Stage 5: Differential conformance testing and container/ELF boundary

**Status:** **Planned / Open scope** (the C1 live discovery probes in [`docs/projects/redis-c1/`](../../redis-c1/README.md) and the #5894 multibulk image smoke check are **empirical evidence**, not proved implementation conformance).

- **Open scope:**
  - Reproducible differential conformance harness running extracted Lean models against pinned `redis-server` `8.12.0` (clearly labeled *Tested*, never conflated with *Proved*).
  - Container artifact/loader obligations from [docs/projects/systems/containers.md#real-images-loading-redis](../../systems/containers.md#real-images-loading-redis), preserving the thread-creation boundary (`bioInit` → parallel x86-64 machine required).

---

## 2. First-party sources and scholarly references

No papers or upstream source files are bundled in this repository (per [`AGENTS.md`](../../../../AGENTS.md) and [`docs/design.md`](../../../design.md#citations-and-claims)). Empirical claims were verified against the public first-party sources below (accessed 2026-11-30):

### First-party Redis sources

- **Redis OSS `8.12.0` GA (pinned tag & commit):** `redis/redis` tag `8.12.0`, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2` (<https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2>); full machine-readable image, docs, and bundled-module pins in [`docs/projects/redis-c1/reference.json`](../../redis-c1/reference.json):
  - `src/networking.c:3250` (`processInlineBuffer`) and `src/networking.c:3398-3618` (`processMultibulkBuffer`): wire-level dispatch and multibulk request reader (delimiter skip behavior and nonpositive count handling).
  - `src/util.c:477-552` (`string2ll`): canonical decimal conversion syntax.
  - `src/config.c:4385`: default 512 MiB bulk-length cap (`proto-max-bulk-len`).
  - `src/t_string.c:914` (`incrDecrCommand`): `OBJ_STRING` type check, `getLongLongFromObjectOrReply`, and signed 64-bit `LLONG_MIN`/`LLONG_MAX` overflow check.
  - `src/server.c:3429` (`InitServerLast`) and `src/bio.c:127-179` (`bioInit`): unconditional `pthread_create` spawning of `BIO_WORKER_NUM` background threads at startup.
  - `redis.conf` (`# THREADED I/O`): single-threaded command loop vs background threads and optional `io-threads`.
- **Redis official documentation:**
  - *RESP protocol specification:* <https://redis.io/docs/latest/develop/reference/protocol-spec/>
  - *Transactions:* <https://redis.io/docs/latest/develop/using-commands/transactions/>
  - *Replication:* <https://redis.io/docs/latest/operate/oss_and_stack/management/replication/>
  - *Command references:* [GET](https://redis.io/docs/latest/commands/get/), [SET](https://redis.io/docs/latest/commands/set/), [DEL](https://redis.io/docs/latest/commands/del/), [LPUSH](https://redis.io/docs/latest/commands/lpush/), [LPOP](https://redis.io/docs/latest/commands/lpop/), [INCR](https://redis.io/docs/latest/commands/incr/).

### First-party object-storage sources

- **Amazon S3 User Guide & API Reference (AWS):**
  - *Amazon S3 data consistency model:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/Welcome.html#ConsistencyModel>
  - *Conditional requests:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/conditional-requests.html>
  - *Replicating objects within and across Regions:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/replication.html>
  - *API Reference (`GetObject`, `DeleteObject`):* <https://docs.aws.amazon.com/AmazonS3/latest/API/API_GetObject.html>, <https://docs.aws.amazon.com/AmazonS3/latest/API/API_DeleteObject.html>
  - *AWS News Blog (2020-12-01):* <https://aws.amazon.com/blogs/aws/amazon-s3-update-strong-read-after-write-consistency/>
- **Hetzner Object Storage documentation:**
  - *Overview:* <https://docs.hetzner.com/storage/object-storage/overview/>
  - *List of supported actions:* <https://docs.hetzner.com/storage/object-storage/supported-actions/>
  - *Cross-location backup FAQ:* <https://docs.hetzner.com/storage/object-storage/faq/general/#do-you-offer-backup-options-that-work-across-different-locations>
- **Generic weaker S3-compatible object storage counterexamples:**
  - *OpenStack Swift — Architectural Overview, Middleware (`s3api`), S3/Swift Compatibility Matrix:* <https://docs.openstack.org/swift/latest/overview_architecture.html>, <https://docs.openstack.org/swift/latest/middleware.html>, <https://docs.openstack.org/swift/latest/s3_compat.html>
  - *Ceph Object Gateway (RGW) — S3 API & Multi-Site:* <https://docs.ceph.com/en/latest/radosgw/s3/>, <https://docs.ceph.com/en/latest/radosgw/multisite/>

### Scholarly references

- **Herlihy & Wing (1990):** M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent Objects*, ACM TOPLAS 12(3), 463–492, 1990, doi:[10.1145/78969.78972](https://doi.org/10.1145/78969.78972).
- **Lamport (1979):** L. Lamport, *How to Make a Multiprocessor Computer That Correctly Executes Multiprocess Programs*, IEEE Trans. Computers C-28(9), 690–691, 1979, doi:[10.1109/TC.1979.1675439](https://doi.org/10.1109/TC.1979.1675439).
- **Alpern & Schneider (1985):** B. Alpern and F. B. Schneider, *Defining Liveness*, Inf. Process. Lett. 21(4), 181–185, 1985, doi:[10.1016/0020-0190(85)90056-0](https://doi.org/10.1016/0020-0190(85)90056-0).
- **Vogels (2009):** W. Vogels, *Eventually Consistent*, Commun. ACM 52(1), 40–44, 2009, doi:[10.1145/1435417.1435432](https://doi.org/10.1145/1435417.1435432).
- **Bailis & Ghodsi (2013):** P. Bailis and A. Ghodsi, *Eventual Consistency Today: Limitations, Extensions, and Beyond*, Commun. ACM 56(5), 55–63, 2013, doi:[10.1145/2447976.2447992](https://doi.org/10.1145/2447976.2447992).
- **Goguen & Burstall (1992):** J. A. Goguen and R. M. Burstall, *Institutions: Abstract Model Theory for Specification and Programming*, J. ACM 39(1), 95–146, 1992, doi:[10.1145/147508.147524](https://doi.org/10.1145/147508.147524) (`goguen-burstall-1992` in [`references.bib`](../../../../references.bib)).

---

## 3. Reconciliation checklist

- [x] **Redis command core (#5848) & multibulk wire grammar (#5894) reconciled:**
  - [x] Documented exact `Servers` region placement (`Silmaril/Servers/Redis/`), module paths, and target `lake build --wfail` commands in [README.md](README.md).
  - [x] Replaced **Proposed** multibulk/argv/store/reply shapes in [protocol-and-data.md](protocol-and-data.md) with verified `Defs.lean`/`Thms.lean`/`Checks.lean` declarations and documented pinned Redis `8.12.0` differences.
  - [x] Documented the checked `Outcomes` (`QueryRel`) lattice, feature-fragment and `Kv` embeddings, and `History.Valid` well-formedness constraints in [semantics-and-vm.md](semantics-and-vm.md).
  - [x] Listed Redis in the project index (#5848), now under [Databases and analytics](../README.md#redis).
- [x] **C1 reference coverage inventory (#5852) reconciled:**
  - [x] Cross-linked [`docs/projects/redis-c1/README.md`](../../redis-c1/README.md), `reference.json`, `inventory.json`, and `coverage.toml` with the pinned Redis `8.12.0` GA commit (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`).
- [x] **History, SC, blocks, server room, and game bridges (#5910) reconciled:**
  - [x] Added worked SC vs real-time (`sc_without_real_time`) and block vs interleaving (`interleaved_not_blockAtomic`) examples in [concurrency-and-storage.md](concurrency-and-storage.md).
  - [x] Documented landed `Institution` (`Servers.room`, `State.Hist`, `state_linearizable_without_client_order`) and `Game` (`Games.Strategy`, `completed_run_iff`, `concurrent_play`) bridges with explicit observation distinctions in [repo-bridges.md](repo-bridges.md).
- [x] **Object consistency (#5847) & fixed-key Redis bridge (#5902) reconciled:**
  - [x] Documented `ObjectStore.strong` vs `ObjectStore.replicated`, conditional convergence (`ReplicaRun.converges`, `convergent_continuation`), fixed-key `ObjectStoreBridge` (including `DEL` acknowledgement collapse), the checked stale-replica case (`staleEvents`), and provider-neutral models vs AWS S3 / Hetzner / Swift / Ceph claims in [concurrency-and-storage.md](concurrency-and-storage.md) and [repo-bridges.md](repo-bridges.md).
- [x] **Scheduling-trace VM (#5861, merged at `854ef5e91617ced09d10318c054e193c635c4803`, green PR CI `46388148332`) reconciled:**
  - [x] Removed stale VM candidate labels and documented exact public `Silmaril.Servers.Redis.Trace.{Defs,Thms}` types/theorems, scoped completeness over schedules, and reproducible `tools/redis-trace/Demo.lean` invocation and observations in [README.md](README.md), [semantics-and-vm.md](semantics-and-vm.md), and [repo-bridges.md](repo-bridges.md).
  - [x] Noted separate landed standalone C1 slices (#5919 `Session`, #5936 `Transaction`, #5946 `Lifetime`) without claiming cross-layer integration.
