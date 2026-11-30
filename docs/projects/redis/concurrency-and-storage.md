# Concurrency, consistency models, and object-storage comparison

This document analyzes two closely related consistency axes for Redis formalization:
1. **Single-thread command execution, atomic granularity, and SC vs linearizability** inside a Redis server and across client connections.
2. **Eventual consistency as liveness under assumptions** and **scoped AWS S3 vs generic weaker object storage** (explaining why "S3-compatible API" does not imply AWS S3's consistency guarantee).

All empirical facts below cite first-party upstream documentation or pinned source lines. All Redis/S3 Lean bridge interfaces are **Proposed** unless linked to an existing file on `main`.

---

## 1. Single-thread execution, atomic granularity, and SC vs linearizability

### What "single-threaded Redis" does and does not mean

It is essential to separate **command-execution semantics** from **OS-level process threading**:

- **Command-execution semantics (single-threaded main loop):** In standalone Redis, the event loop executes each individual command sequentially to completion against the in-memory keyspace. Two ordinary commands never interleave mid-execution on the data structures.
- **OS process threads (NOT single-threaded at the syscall level):**
  - *First-party evidence (pinned Redis `8.12.0`, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`):*
    - `src/server.c:3429` (`InitServerLast`) unconditionally calls `bioInit()` and `initThreadedIO()`.
    - `src/bio.c:171-178` (`bioInit`) unconditionally calls `pthread_create` for all `BIO_WORKER_NUM` background worker threads (lazy freeing, background file closing, AOF fsync) at server startup.
    - `redis.conf` (`# THREADED I/O`) notes: *"Redis is mostly single threaded, however there are certain threaded operations such as UNLINK, slow I/O accesses and other things that are performed on side threads"*, and optional `io-threads` offload socket `read`/`write` and protocol parsing to worker threads while command execution stays on the main thread.
- **Consequence for Silmaril layers:**
  - At the **Server institution level** (`Silmaril.Servers.Core`), a standalone Redis primary is cleanly modeled as an **atomic-handler server** (`Machine.server` or `Machine.pipeServer`) whose handler steps atomically on the keyspace.
  - At the **Container / Linux process level** ([docs/projects/containers.md](../containers.md#real-images-loading-redis)), `redis-server` executes `clone(CLONE_THREAD)` at startup via `bioInit()`, so under `Containers.Machine.seqPolicy` its `wlp` fails by design; verifying the binary itself requires the planned parallel x86-64 machine semantics (not a fake sequential claim).

### Atomic granularity in Redis

"Atomic" in Redis depends strictly on which construct is used. Formal specs must encode each boundary faithfully:

| Construct | Atomic boundary | What CAN interleave | First-party basis |
| --- | --- | --- | --- |
| **Single command** (`GET`, `SET`, `INCR`, `MGET`, `MSET`, `RENAME`) | Entire command (including multi-key reads/writes) executes as one atomic step on the keyspace. | Nothing during the command; other clients interleave before and after. | Redis single-threaded command loop. |
| **Pipelining** (multiple commands sent on one TCP connection without waiting) | Each **individual** command is atomic; the pipeline batch is **not** atomic. | Commands from *other* connections may interleave between pipelined commands on connection `c`; responses on `c` stay in FIFO order (`Sen.inOrder`). | [Redis RESP / Pipelining](https://redis.io/docs/latest/develop/reference/protocol-spec/), [`Silmaril.Servers.Core`](../../../Silmaril/Servers/Core/Defs.lean) (`Machine.pipeServer`). |
| **`MULTI` / `EXEC` transaction** | Queued commands execute together as one **isolated** batch at `EXEC` with no interleaving from other clients. **No rollback on runtime errors.** | Commands from other clients interleave freely *while* commands are being queued between `MULTI` and `EXEC`. | [Redis Transactions](https://redis.io/docs/latest/develop/using-commands/transactions/): syntax/arity errors at queue time abort `EXEC`; runtime errors (e.g., `LPOP` on a string returning `-WRONGTYPE`) return an error element in the `EXEC` reply array while remaining queued commands still execute. |
| **`WATCH` + `MULTI` / `EXEC`** | Optimistic CAS check-and-execute at `EXEC` time; aborts (returning null array in RESP2 / null in RESP3) if any watched key was modified since `WATCH`. | Arbitrary client writes between `WATCH`, client reads, `MULTI`, and `EXEC`. Not a pessimistic lock. | [Redis Transactions — Optimistic locking](https://redis.io/docs/latest/develop/using-commands/transactions/). |
| **Lua scripts (`EVAL`/`EVALSHA`) & Functions** | Entire script runs as one atomic step on the keyspace (modulo `SCRIPT KILL` / timeout). | Nothing during script execution. | Redis programmability contract. |
| **Async replication + `WAIT`** | **Not** globally atomic/linearizable across failover or replica reads. | Replicas lag asynchronously; `WAIT` waits for replica ACKs but explicitly does **not** make Redis a strongly consistent CP system—acknowledged writes can still be lost on failover. | [Redis Replication](https://redis.io/docs/latest/operate/oss_and_stack/management/replication/). |

### Sequential consistency (SC) vs linearizability

The repository's existing server core—[`Silmaril.Servers.Core`](../../../Silmaril/Servers/Core/Defs.lean) ([Thms](../../../Silmaril/Servers/Core/Thms.lean)) and [`Silmaril.Servers.Conn`](../../../Silmaril/Servers/Conn/Defs.lean) ([Thms](../../../Silmaril/Servers/Conn/Thms.lean))—already formalizes both notions over multi-connection request/response traces:

- **Linearizability (`Sen.lin S`, proved equal to Herlihy–Wing 1990 `State.Linearizable` in `Silmaril.Servers.State.Traces`):**
  There exists a total sequential history `L ∈ S` of atomic handler runs placed at linearization points between each request's arrival (`Event.recv`) and its response (`Event.send`). Crucially, it respects **real-time precedence**: if request `a`'s response is sent before request `b` arrives (`RetBeforeCall`), then `a` must precede `b` in `L`.
  - *Standalone single-primary Redis* (using atomic command execution and in-order per-connection TCP replies) corresponds to `Machine.pipeServer`, which `Silmaril.Servers.Core.Thms` already proves refines `Machine.server`, satisfies `Sen.lin`, and satisfies `Sen.inOrder`.
  - *Composability:* Herlihy–Wing linearizability is **local** (composable across independent objects), so single-key commands on disjoint keys compose cleanly—whereas multi-key Redis commands (`MGET`, `MSET`, `RENAME`, `MULTI`/`EXEC`) couple keys and must be linearized over the whole keyspace state.
- **Sequential consistency (`Sen.sc S`, Lamport 1979):**
  There exists some reordering of the trace that preserves the event order on each individual connection (`Trace.onConn c`) and is linearizable for `S`. Real-time ordering **across distinct connections** is ignored.
  - `Sen.sc_of_lin` (existing in `Silmaril.Servers.Core.Thms`) proves linearizability implies SC.
  - `Silmaril.Servers.Conn` already proves SC is **strictly weaker** than linearizability via `counterTrace` (`counter_sc` and `counter_not_lin`).
  - *Non-composability:* Unlike linearizability, SC is **not** compositional across independent objects.

### Worked example: Redis counter trace separating SC from linearizability

Consider a single key `"c"` initially absent (so `INCR "c"` starts at `0 → 1`, matching `Silmaril.Servers.Conn.counterTrace` lifted to Redis):

```text
Time 1: Conn 0 sends  INCR "c"
Time 2: Conn 0 recvs  :2          (request ⟨0, 0⟩ completes before Conn 1 even starts!)
Time 3: Conn 1 sends  INCR "c"
Time 4: Conn 1 recvs  :1
```

- **Linearizable? No.** Real time forces `⟨0, 0⟩` before `⟨1, 0⟩` because `⟨0, 0⟩` returned at Time 2 before `⟨1, 0⟩` arrived at Time 3. In any sequential Redis history from empty state, the first `INCR "c"` must return `:1`, not `:2`.
- **Sequentially consistent? Yes.** Each connection has only one request, so reordering `⟨1, 0⟩` before `⟨0, 0⟩` preserves per-connection order (`Trace.onConn 0` and `Trace.onConn 1` are unchanged) and yields the valid sequential Redis history `[(INCR "c", :1), (INCR "c", :2)]`.
- **Where this arises in practice:** A standalone single-primary Redis instance can **never** produce this trace (it violates `Machine.pipeServer` linearizability), whereas a replicated setup serving reads from an asynchronously lagging replica or a reordered proxy can violate real-time linearizability while still appearing sequentially consistent (or even weaker!).

---

## 2. Eventual consistency as liveness under assumptions

### Why eventual consistency is NOT a finite-trace safety property

A **safety property** is falsifiable by a finite bad prefix; a **liveness property** asserts that "something good eventually happens" so every finite prefix can still be extended to a satisfying infinite run (Alpern & Schneider 1985; cf. [`Silmaril.Semantics.StreamMonitors`](../../../Silmaril/Semantics/StreamMonitors/Defs.lean) and [`Silmaril.Servers.Live`](../../../Silmaril/Servers/Live/Defs.lean)).

Pure eventual consistency—*"if no new updates are made to a given data item, eventually all accesses to that item will return the last updated value"* (Vogels 2009)—is **strictly a liveness property on infinite runs**, not a finite-trace safety property:

- After `PUT k v` completes, observing stale reads `GET k → old` for `1, 2, …, N` consecutive requests on any finite prefix `t` **never** falsifies eventual consistency, because the replica could still converge at step `N + 1`.
- Consequently, the finite-trace `Silmaril.Servers.Core.Model` alone **cannot** distinguish an eventually consistent store from a broken store that never propagates writes!
- Just as [`Silmaril.Servers.Live`](../../../Silmaril/Servers/Live/Defs.lean) lifts safety (`ISen.always φ`) and request-answer liveness (`ISen.answered`) onto infinite observations `ITrace A`, formalizing eventual consistency requires **splitting the specification into two halves**:
  1. **Finite-prefix safety (`Sen` / `ISen.always`):** No out-of-thin-air values (every returned value was previously written or initial), optional session guarantees (monotonic reads, read-your-writes, monotonic writes, causal visibility), and **convergence stability** (once converged with no new writes, reads do not regress to older values).
  2. **Infinite-run convergence liveness (`ISen` / `Silmaril.Logic.Temporal.LTL`):** Under explicit environment and scheduler assumptions, if writes to key `k` become quiescent, there exists a finite time `T` after which every read of `k` returns the converged value.

### Explicit assumptions required for convergence liveness

Convergence cannot be proved unconditionally. Any Lean liveness theorem for eventual consistency (whether for Redis async replicas or weak object storage) must list its exact assumptions as hypotheses (never hidden):

| Assumption | Role in the proof | What breaks if omitted |
| --- | --- | --- |
| **Quiescence on key `k`** | `∃ t₀, ∀ t ≥ t₀`, no new write to `k` arrives. | Perpetual writes can keep replicas permanently lagging behind the latest write. |
| **Communication / anti-entropy fairness** | Every pending replication or gossip message between live replicas is eventually delivered (weak fairness, analogous to `Machine.IRun.Fair` in [`Servers.Live`](../../../Silmaril/Servers/Live/Defs.lean)). | A permanent network partition or starved replication task prevents convergence forever. |
| **Non-Byzantine crash-recovery / liveness of replicas** | Participating replicas eventually execute enabled replication steps and do not fabricate arbitrary values. | A permanently crashed replica holding the only copy of a write loses it permanently. |
| **Deterministic conflict resolution (Strong Eventual Consistency vs plain EC)** | Concurrent writes resolve via a total order (e.g., deterministic LWW tie-breaking) or a join-semilattice (CRDT); otherwise convergence requires an explicit reconciliation protocol. | Two replicas receiving concurrent `PUT k "a"` and `PUT k "b"` in opposite orders can settle on different values permanently. |

In **Redis asynchronous replication**, note an even sharper distinction: even with fair links, a **primary failover** before the replication stream drains can permanently discard an acknowledged write (even if `WAIT` returned, as [Redis Replication](https://redis.io/docs/latest/operate/oss_and_stack/management/replication/) explicitly documents). Thus Redis async replication satisfies **replica-to-primary convergence** only during a stable-primary epoch (or under a no-unreplicated-failover hypothesis), NOT unconditional durability or linearizability.

---

## 3. Scoped AWS S3 vs generic weaker object storage

A common formalization pitfall is treating *"S3-compatible"* as a single consistency model—either assuming all S3-compatible stores are eventually consistent (outdated for AWS S3 since December 2020) or assuming all S3-compatible stores provide AWS S3's strong read-after-write consistency (false for generic third-party or multi-site S3-compatible implementations).

### First-party evidence: AWS S3's strong consistency is real, AND explicitly scoped

According to the official [Amazon S3 User Guide — Data consistency model](https://docs.aws.amazon.com/AmazonS3/latest/userguide/Welcome.html#ConsistencyModel), [Conditional requests](https://docs.aws.amazon.com/AmazonS3/latest/userguide/conditional-requests.html), and [Replication](https://docs.aws.amazon.com/AmazonS3/latest/userguide/replication.html):

**What AWS S3 guarantees (within a bucket, in all AWS Regions):**
- **Strong read-after-write consistency** for `PUT` (both new objects and overwrites of existing objects) and `DELETE` requests.
- Any `GET`, `HEAD`, `LIST`, S3 Select, ACL, Object Tag, or object metadata read initiated **after** receiving a successful `PUT` or `DELETE` response returns the updated state (new data, absence on delete, and immediate reflection in `LIST`).
- **Atomic single-key updates:** Concurrent `PUT` and `GET` on the same key returns either the old value or the new value, never partial or corrupted bytes.
- **Conditional operations (opt-in CAS):** `PutObject`, `CompleteMultipartUpload`, and `CopyObject` support conditional writes (`If-None-Match` to prevent overwrites; `If-Match` to check an ETag before updating), and `DeleteObject`/`DeleteObjects` support conditional deletes.

**What AWS S3 explicitly does NOT guarantee (scope boundaries):**
1. **No cross-key atomicity:** *"Updates are key-based. There is no way to make atomic updates across keys."* There is no built-in equivalent of Redis `MSET`, `RENAME`, or `MULTI`/`EXEC`.
2. **Concurrent overlapping writers without preconditions:** Without conditional write headers, AWS S3 does not lock keys; simultaneous `PUT`s use internal last-writer-wins with arrival order unpredictable due to network latency (a read after both `PUT`s complete is needed to observe the winner).
3. **Bucket configurations remain eventually consistent:** AWS explicitly documents that deleting a bucket and immediately listing all buckets may still show the deleted bucket, and after enabling versioning on a bucket for the first time, AWS recommends waiting 15 minutes before issuing object writes.
4. **Cross-Region and Same-Region Replication (CRR/SRR) are asynchronous:** Replicated destination buckets are **eventually consistent** relative to the source bucket.

### First-party evidence: Generic "S3 compatibility" does NOT imply AWS S3's consistency guarantee

"S3 compatibility" describes the **HTTP/REST wire interface** (bucket/key paths, SigV4 authentication, HTTP verbs, headers, XML payloads), **not** a vendor's distributed consistency guarantee:

- **OpenStack Swift (`s3api` middleware):** Emulates the AWS S3 REST API ([Swift middleware docs](https://docs.openstack.org/swift/latest/middleware.html), [S3/Swift compatibility matrix](https://docs.openstack.org/swift/latest/s3_compat.html)), while Swift's [Architectural Overview](https://docs.openstack.org/swift/latest/overview_architecture.html) explicitly documents eventual consistency windows—for example, when a container server is under load, object updates are queued locally for the updater so `GET` sees the new object while `LIST` (container listing) lags behind; account quotas are likewise documented as eventually consistent.
- **Ceph RGW multi-site:** Exposes the [Ceph Object Gateway S3 API](https://docs.ceph.com/en/latest/radosgw/s3/), while [multi-site deployments](https://docs.ceph.com/en/latest/radosgw/multisite/) replicate across zones asynchronously, introducing cross-zone eventual consistency windows.
- **Generic S3-compatible / edge-cached / replicated gateways:** Any backend that sits behind an S3 HTTP facade without AWS S3's single-region strong-consistency metadata layer can return stale `GET` or `LIST` results after an acknowledged `PUT` or `DELETE`.

### Formalization principle: decouple API signature from consistency profile

In Silmaril's server-institution style (`Silmaril.Servers.Core`), a storage system's **wire/operation signature** must be parameterized independently of its **consistency model**:

| Consistency profile (Proposed) | Operation granularity | Read-after-write (`GET`/`LIST` after ack'd `PUT`/`DELETE`) | Cross-key atomicity (`a`, `b` together) | Model class |
| --- | --- | --- | --- | --- |
| **Redis single-primary** | Single command, `MGET`/`MSET`, `MULTI`/`EXEC`, Lua | Strong (linearizable via `Machine.pipeServer`) | Yes (`MSET`, `MGET`, `MULTI`/`EXEC`, Lua) | Finite-trace linearizable (`Sen.lin`) + fair liveness (`Servers.Live`) |
| **Redis primary + async replicas** | Per-node atomic commands; async replication stream | Strong on primary (modulo failover loss); **eventual** on replicas | Per-primary atomic; replicas observe prefix of primary stream | Prefix-consistent safety + convergence liveness under quiescence/fairness + failover-loss caveat |
| **Scoped AWS S3 (single bucket, object ops)** | Single-key `PUT`/`DELETE`/`GET`/`HEAD`, bucket `LIST`, optional conditional `If-Match`/`If-None-Match` | **Strong** for object `PUT`/`DELETE`/`GET`/`HEAD`/`LIST` (post-Dec 2020 scope) | **No** (single-key only); bucket config & CRR/SRR remain **eventual** | Linearizable single-key + `LIST` register model (with conditional CAS) over object ops; eventual sub-model for bucket config & replication |
| **Generic S3-compatible / weak object store** | Same S3 REST signature | **Not guaranteed strong** (may serve stale `GET` or stale `LIST` after ack'd `PUT`/`DELETE`) | **No** | Weak safety (no out-of-thin-air) + eventual convergence **liveness under assumptions** |

### Worked comparative trace: four models side by side

Consider two traces—one single-key (`T₁`) and one two-key (`T₂`):

**Trace `T₁` (single-key overwrite + immediate read + list):**
```text
1. Client A: PUT "k" "v1"  → 200 OK
2. Client A: PUT "k" "v2"  → 200 OK
3. Client B: GET "k"       → returns "v1"   (initiated AFTER step 2 returned!)
4. Client B: LIST          → omits "k"      (initiated AFTER step 2 returned!)
```

- **Redis single-primary:** **Forbidden** (violates `Sen.lin`).
- **Scoped AWS S3 (single bucket, object ops):** **Forbidden** (violates AWS S3 strong read-after-write consistency for both `GET` and `LIST`).
- **Redis async replica read (Client B hits lagging replica):** Step 3 **allowed** (stale replica prefix); converges to `"v2"` only as a **liveness** property under quiescent fair replication.
- **Generic weaker S3-compatible object store (e.g., Swift `s3api` under updater lag, or multi-site async RGW):** Step 3 and/or Step 4 **allowed** on finite prefixes; convergence to `"v2"` and presence in `LIST` hold only as **liveness under assumptions**.

**Trace `T₂` (cross-key atomic update):**
```text
1. Client A writes both "a" := "1" and "b" := "1" (initially both absent)
2. Concurrently, Client B reads both "a" and "b" → observes ("1", absent)
```

- **Redis single-primary (`MSET a 1 b 1` + `MGET a b` or `MULTI`/`EXEC`):** **Forbidden** (atomic multi-key step; `MGET` sees either `(absent, absent)` or `("1", "1")`).
- **Scoped AWS S3:** **Allowed** (even though AWS S3 is strongly consistent per object, it has no cross-key atomic `PUT`, so Client A must issue two separate `PUT`s and Client B can linearize between them).
- **Generic weaker S3-compatible object store:** **Allowed** (neither cross-key atomic nor strongly consistent).

## Reconciliation hooks

When the **S3 / eventual storage comparison** PR and **First Lean slice** land, update this document at:
- **Section 1:** Link the landed Redis `Machine` / `Servers.Core` instantiation and any concrete SC-vs-linearizability counterexample module.
- **Section 2 & 3:** Replace the **Proposed** consistency-profile rows with links to the landed Lean definitions for scoped AWS S3, generic eventual object storage, and Redis, plus any proved inclusion/separation theorems and verification commands.
