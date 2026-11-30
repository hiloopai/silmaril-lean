# Staged coverage plan, sources, and reconciliation checklist

This document sets out a staged roadmap for the Redis formalization, pins the primary first-party and scholarly sources backing the design, and provides a reconciliation checklist for the three concurrent workstreams (**First Lean slice**, **Reference coverage inventory**, and **S3 / eventual storage comparison**).

No stage below is claimed complete in this PR.

---

## 1. Staged coverage plan

Each stage has a bounded scope, explicit semantic obligations, and clear non-goals so every pull request remains reviewable under [`AGENTS.md`](../../../AGENTS.md).

### Stage 0: Core slice bootstrap

**Status:** Proposed — aligns with the concurrent First Lean Slice workstream.

- **Scope:**
  - RESP2 wire framing for multibulk arrays of bulk strings (`*`, `$`) and basic replies (`+`, `-`, `:`, `$`, `$-1`, `*`, `*-1`), with explicit `ok` / `incomplete` / `malformed` outcomes.
  - Argv grammar and typed AST for a minimal deterministic string/keyspace core: `PING`, `ECHO`, `GET`, `SET` (basic + `NX`/`XX`/`GET`), `DEL`, `EXISTS`, `TYPE`, `INCR`, `DECR`, `INCRBY`, `MGET`, `MSET`.
  - Typed store (`String` values, signed 64-bit decimal integer parsing/overflow for `INCR`/`DECR`) backed abstractly by `Key → Option Value` and concretely by a canonical finite map (e.g., `BytesMap` or `AList`).
  - Single-command relational semantics + finite choice-trace VM with soundness and existential completeness on Stage 0.
- **Proof obligations:**
  - RESP2 frame encode/decode round trip and framing soundness/completeness.
  - Argv parser soundness/completeness and render round trip.
  - Signed 64-bit overflow and canonical decimal parsing laws for `INCR`/`DECR`.
  - Concrete-to-abstract store projection and choice-trace VM soundness + existential completeness.
- **Explicit non-goals:** No TTL/expiry, no non-string collections, no `MULTI`/`EXEC`, no concurrency/network traces, no persistence, no RESP3.

### Stage 1: Core Redis data structures and nondeterminism

**Status:** Planned.

- **Scope:**
  - Add **Lists** (`LPUSH`, `RPUSH`, `LPOP`, `RPOP`, `LLEN`, `LRANGE`, `LINDEX`), **Sets** (`SADD`, `SREM`, `SISMEMBER`, `SCARD`, `SMEMBERS`, `SPOP`, `SRANDMEMBER`), **Hashes** (`HSET`, `HGET`, `HDEL`, `HEXISTS`, `HLEN`, `HGETALL`, `HKEYS`, `HVALS`), and **Sorted Sets** (`ZADD`, `ZREM`, `ZSCORE`, `ZCARD`, `ZRANGE`, `ZINCRBY`), plus `RENAME`, `KEYS`, `RANDOMKEY`.
  - Inline command framing (`processInlineBuffer`) normalized to the same `argv` layer as multibulk.
- **Proof obligations:**
  - Universal `WRONGTYPE` preservation (type mismatch never mutates store).
  - Missing-key polymorphism and **empty-container auto-deletion** invariant across Lists, Sets, Hashes, and Sorted Sets (and non-deletion of empty Strings).
  - Nondeterministic choice-trace witnesses (`pickBytes`, `permOrder`) with VM soundness and existential completeness without enumerating set permutations or keyspaces.
  - Cross-command invariant preservation on mixed API sequences (e.g., `LPUSH` → `GET` (`-WRONGTYPE`) → `LPOP` (auto-delete) → `SET`).
- **Explicit non-goals:** No blocking list pops (`BLPOP`), no `SCAN` cursor hashing details, no IEEE 754 NaN-producing scripts, no expiry yet.

### Stage 2: Expiry, transactions, pipelining, and server-institution bridge

**Status:** Planned.

- **Scope:**
  - Key expiry (`EXPIRE`, `PEXPIRE`, `EXPIREAT`, `PEXPIREAT`, `TTL`, `PTTL`, `PERSIST`, `SET ... EX/PX/EXAT/PXAT/KEEPTTL`) with monotonic clock-tick choices (`tickTo`) and lazy-expiry transparency.
  - Connection-scoped state: `SELECT` (logical DBs), `MULTI` / `EXEC` / `DISCARD` (queue-time syntax abort vs runtime no-rollback semantics), and `WATCH` / `UNWATCH` (optimistic CAS).
  - Bridge into `Silmaril.Servers.Core`, `Silmaril.Servers.Conn`, `Silmaril.Servers.Live`, and `Silmaril.Servers.Tcp`:
    - `Machine.pipeServer` instantiation for pipelined multi-connection Redis;
    - Linearizability (`Sen.lin`), SC (`Sen.sc`), in-order replies (`Sen.inOrder`), and fair-scheduler request-answer liveness (`PRun.answered`);
    - Worked Redis counter separation proof (`Sen.sc` strictly weaker than `Sen.lin`).
- **Proof obligations:**
  - `SET` without `KEEPTTL` clears existing expiry; expired keys behave identically to absent keys across all commands (including `WRONGTYPE` checks and `SET NX`).
  - `MULTI`/`EXEC` atomicity and explicit no-rollback behavior on runtime errors.
  - `WATCH` invalidation on concurrent mutations across connections.
  - `Servers.Tcp`-style RESP stream reading with rechunking invariance.
- **Explicit non-goals:** No Lua/Functions, no Pub/Sub, no replication, no cluster slots.

### Stage 3: RESP3, streaming framing, Pub/Sub, and interactive games

**Status:** Planned.

- **Scope:**
  - RESP3 wire codec (`_`, `#`, `,`, `(`, `!`, `=`, `%`, `|`, `~`, `>`, streamed strings/aggregates) and `HELLO 2` / `HELLO 3` protocol negotiation.
  - Abstract `Reply` projections to both RESP2 and RESP3.
  - Blocking commands (`BLPOP`, `BRPOP`) and Pub/Sub (`SUBSCRIBE`, `UNSUBSCRIBE`, `PUBLISH`) modeled via `Silmaril.Games` (`GInst` / `DGInst`), capturing push frames and blocking vs silent divergence.
  - Bounded `SCAN` cursor contract (weak guarantee: every key present throughout a full cursor cycle is returned at least once; duplicates allowed).
- **Proof obligations:**
  - RESP2 vs RESP3 semantic equivalence up to wire-reply projection.
  - Streaming chunk-boundary acceptor correctness via `Silmaril.Semantics.Streams` / `Acceptors`.

### Stage 4: Replication, eventual consistency, and object-storage comparison

**Status:** Planned — aligns with the concurrent S3 / eventual storage comparison workstream.

- **Scope:**
  - Redis asynchronous replication model (`REPLICAOF`, replication offset stream, `WAIT` acknowledgment semantics, and failover write-loss counterexample).
  - Generic eventual-consistency framework over `ITrace` / `ISen` (and/or `Logic.Temporal.LTL`): finite-prefix safety paired with convergence liveness under explicit quiescence, link-fairness, crash-recovery, and conflict-resolution assumptions.
  - Scoped AWS S3 single-bucket strong object-consistency model (including conditional writes `If-Match`/`If-None-Match`, explicit non-atomicity across keys, eventual bucket config, and async CRR/SRR) vs generic weaker S3-compatible object storage (e.g., Swift `s3api` / multi-site async RGW).
- **Proof obligations:**
  - Trace-inclusion and separation theorems comparing single-primary Redis, async-replicated Redis, scoped AWS S3, and generic eventual object storage.
  - Non-vacuity (fair convergent runs exist) and counterexamples showing each omitted assumption breaks convergence.

### Stage 5: Differential conformance testing and container/ELF boundary

**Status:** Planned.

- **Scope:**
  - Executable differential test harness running the extracted Lean choice-trace VM / RESP codec against a pinned upstream `redis-server` binary (recorded by exact release version/digest, kept clearly labeled as *Tested*, never conflated with *Proved*).
  - Container artifact/loader obligations from [docs/projects/containers.md#real-images-loading-redis](../containers.md#real-images-loading-redis) (pinned OCI manifest, SHA-256 checked store, ELF load facts, security profile), keeping the thread-creation boundary (`bioInit` → parallel x86-64 machine required) explicit.

---

## 2. First-party sources and scholarly references

No papers or upstream source files are bundled in this repository (per [`AGENTS.md`](../../../AGENTS.md) and [`docs/design.md`](../../design.md#citations-and-claims)). All empirical claims in this documentation were verified against the public first-party sources below on 2026-11-30:

### First-party Redis sources

- **Redis upstream repository (pinned release `8.12.0`):** `redis/redis` tag `8.12.0`, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2` (<https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2>):
  - `src/networking.c:3250` (`processInlineBuffer`) and `src/networking.c:3398` (`processMultibulkBuffer`): wire-level dispatch on leading `*` byte vs inline protocol.
  - `src/t_string.c:914` (`incrDecrCommand`): `OBJ_STRING` type check, `getLongLongFromObjectOrReply`, and signed 64-bit `LLONG_MIN`/`LLONG_MAX` overflow check.
  - `src/server.c:3429` (`InitServerLast`) and `src/bio.c:127-179` (`bioInit`): unconditional `pthread_create` spawning of `BIO_WORKER_NUM` background threads at startup.
  - `redis.conf` (`# THREADED I/O`): single-threaded command execution vs background threads (`UNLINK`, BIO) and optional `io-threads` for socket I/O and protocol parsing.
- **Redis official documentation:**
  - *RESP protocol specification:* <https://redis.io/docs/latest/develop/reference/protocol-spec/> (RESP2 and RESP3 type tables, CRLF framing, inline commands, pipelining).
  - *Transactions:* <https://redis.io/docs/latest/develop/using-commands/transactions/> (`MULTI`/`EXEC`, queue-time syntax error abort vs runtime no-rollback, `DISCARD`, `WATCH` optimistic CAS).
  - *Replication:* <https://redis.io/docs/latest/operate/oss_and_stack/management/replication/> (asynchronous replication, replica ACKs, and explicit statement that `WAIT` does not turn Redis into a strongly consistent CP system).
  - *Command references (`GET`, `SET`, `INCR`):* <https://redis.io/docs/latest/commands/get/>, <https://redis.io/docs/latest/commands/set/>, <https://redis.io/docs/latest/commands/incr/>.

### First-party object-storage sources

- **Amazon S3 User Guide (AWS):**
  - *Amazon S3 data consistency model:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/Welcome.html#ConsistencyModel> (strong read-after-write consistency for object `PUT`/`DELETE` and `GET`/`HEAD`/`LIST`/ACLs/tags/metadata in all AWS Regions; atomic single-key updates; explicit absence of cross-key atomicity; concurrent-writer last-writer-wins; eventual consistency of bucket configurations including delete-bucket/list-buckets and enabling versioning with 15-minute propagation guidance).
  - *Conditional requests:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/conditional-requests.html> (conditional reads, conditional writes on `PutObject`/`CompleteMultipartUpload`/`CopyObject` via `If-None-Match`/`If-Match`, conditional deletes).
  - *Replicating objects within and across Regions:* <https://docs.aws.amazon.com/AmazonS3/latest/userguide/replication.html> (asynchronous live CRR/SRR replication).
  - *AWS News Blog (2020-12-01):* <https://aws.amazon.com/blogs/aws/amazon-s3-update-strong-read-after-write-consistency/>.
- **Generic weaker S3-compatible object storage counterexamples:**
  - *OpenStack Swift — Architectural Overview:* <https://docs.openstack.org/swift/latest/overview_architecture.html> (explicit eventual consistency windows for container listings queued to the local updater under load).
  - *OpenStack Swift — Middleware (`s3api`) & S3/Swift Compatibility Matrix:* <https://docs.openstack.org/swift/latest/middleware.html>, <https://docs.openstack.org/swift/latest/s3_compat.html> (S3 REST API emulation over Swift, plus eventual consistency of account quotas).
  - *Ceph Object Gateway (RGW) — S3 API & Multi-Site:* <https://docs.ceph.com/en/latest/radosgw/s3/>, <https://docs.ceph.com/en/latest/radosgw/multisite/> (S3-compatible API over asynchronously replicated multi-site zones).

### Scholarly references

- **Herlihy & Wing (1990):** M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent Objects*, ACM TOPLAS 12(3), 463–492, 1990, doi:[10.1145/78969.78972](https://doi.org/10.1145/78969.78972).
- **Lamport (1979):** L. Lamport, *How to Make a Multiprocessor Computer That Correctly Executes Multiprocess Programs*, IEEE Trans. Computers C-28(9), 690–691, 1979, doi:[10.1109/TC.1979.1675439](https://doi.org/10.1109/TC.1979.1675439).
- **Alpern & Schneider (1985):** B. Alpern and F. B. Schneider, *Defining Liveness*, Inf. Process. Lett. 21(4), 181–185, 1985, doi:[10.1016/0020-0190(85)90056-0](https://doi.org/10.1016/0020-0190(85)90056-0).
- **Vogels (2009):** W. Vogels, *Eventually Consistent*, Commun. ACM 52(1), 40–44, 2009, doi:[10.1145/1435417.1435432](https://doi.org/10.1145/1435417.1435432).
- **Bailis & Ghodsi (2013):** P. Bailis and A. Ghodsi, *Eventual Consistency Today: Limitations, Extensions, and Beyond*, Commun. ACM 56(5), 55–63, 2013, doi:[10.1145/2447976.2447992](https://doi.org/10.1145/2447976.2447992).
- **Goguen & Burstall (1992):** J. A. Goguen and R. M. Burstall, *Institutions: Abstract Model Theory for Specification and Programming*, J. ACM 39(1), 95–146, 1992, doi:[10.1145/147508.147524](https://doi.org/10.1145/147508.147524) (`goguen-burstall-1992` in [`references.bib`](../../../references.bib)).

---

## 3. Reconciliation checklist

Use this checklist to reconcile `docs/projects/redis/` once the three concurrent workstreams land on `main`:

- [ ] **First Lean slice PR merged:**
  - [ ] Add actual Lean region, module paths, and `lake build --wfail` / `make check` verification commands to [README.md](README.md) and [roadmap.md](roadmap.md#stage-0-core-slice-bootstrap).
  - [ ] Replace **Proposed** RESP/argv/AST/store/reply shapes in [protocol-and-data.md](protocol-and-data.md) with links to actual `Defs.lean` and `Thms.lean` headers.
  - [ ] Replace **Proposed** choice-trace VM shapes in [semantics-and-vm.md](semantics-and-vm.md) with actual declaration and theorem names, recording exact axiom checks (`propext`, `Classical.choice`, `Quot.sound`).
  - [ ] Add a row for Redis to [`docs/projects/README.md`](../README.md) once the first Lean slice is checked on `main`.
- [ ] **Reference coverage inventory PR merged:**
  - [ ] Cross-link the inventory file/manifest from [README.md](README.md) and [roadmap.md](roadmap.md).
  - [ ] Align Stage 0–3 command lists and pinned Redis version/source commit with the inventory's exact pin.
- [ ] **S3 / eventual storage comparison PR merged:**
  - [ ] Link landed Lean storage/consistency models and separation theorems into [concurrency-and-storage.md](concurrency-and-storage.md) and [repo-bridges.md](repo-bridges.md).
  - [ ] Record any new registered rooms, institutions, or comorphisms in [repo-bridges.md](repo-bridges.md#1-existing-rooms-institutions-and-semantic-infrastructure-on-main).
