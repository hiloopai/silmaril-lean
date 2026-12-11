# Concurrency, consistency models, and object-storage comparison

This document reconciles the concurrency and storage analysis (#5856) with the Lean models and proofs merged on `main`:

- **#5910:** Redis completed-history **SC vs real-time** (`Silmaril.Servers.Redis.History`) and **block atomicity vs command interleaving** (`Silmaril.Servers.Redis.Blocks`).
- **#5847:** Single-key **strong vs replicated object storage** (`Silmaril.Servers.ObjectStore`) and **conditional replica convergence** (`Silmaril.Servers.ObjectStore.Progress`), companion notes in [docs/projects/formats/object-storage-consistency.md](../../formats/object-storage-consistency.md).
- **#5902:** Fixed-key **Redis-to-object-register history bridge** (`Silmaril.Servers.Redis.ObjectStore`).

Every section separates **Checked on `main`**, **Empirical Redis OSS `8.12.0` / provider documentation evidence**, and **Open scope**.

---

## 1. Single-thread execution, SC vs real time, and block vs interleaving

### Empirical Redis OSS `8.12.0` threading vs command atomicity

Command-level atomicity is distinct from OS-level process threading:

- **Command execution (empirical Redis `8.12.0`):** In standalone Redis, the main event loop executes each ordinary command sequentially to completion against the in-memory keyspace.
- **OS process threads (empirical Redis `8.12.0`, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`):**
  - `src/server.c:3429` (`InitServerLast`) unconditionally calls `bioInit()` and `initThreadedIO()`.
  - `src/bio.c:171-178` (`bioInit`) unconditionally spawns `BIO_WORKER_NUM` background threads via `pthread_create` (lazy freeing, file closing, AOF fsync).
  - `redis.conf` (`# THREADED I/O`) documents side threads for `UNLINK`/I/O and optional `io-threads` for socket I/O and protocol parsing.
  - Consequence for the container boundary ([docs/projects/systems/containers.md](../../systems/containers.md#real-images-loading-redis)): `redis-server` executes `clone(CLONE_THREAD)` at startup, so `Containers.Machine.seqPolicy` rejects it by design; binary verification requires the planned parallel x86-64 machine semantics.

### Checked SC vs real-time scheduling (`Silmaril.Servers.Redis.History`, #5910)

[`Silmaril/Servers/Redis/History/Defs.lean`](../../../../Silmaril/Servers/Redis/History/Defs.lean) defines sequential consistency directly over completed Redis histories (`History.Valid`):

- `History.schedule order := order.map fun request => (request.id, request.command)`
- `Invocation.ClientBefore first second : Prop := first.client = second.client ∧ first.invoked < second.invoked` (preserves per-client invocation order, including pipelining).
- `SCOrder history order : Prop := history.Valid ∧ order.Perm history ∧ order.Pairwise (fun first second => ¬ second.ClientBefore first)` (drops cross-client real-time constraints).
- `sc : Outcomes History Observation := fun store history outcome => ∃ order, SCOrder history order ∧ run store order.schedule = outcome`
- `MatchesReplies (reply : Nat → Reply) (log : List (State.Op Command Reply)) : Prop := ∀ op ∈ log, op.resp = reply op.id`
- `SequentiallyConsistent store history reply : Prop := ∃ outcome, sc store history outcome ∧ MatchesReplies reply outcome.1`

**Checked theorems ([`Silmaril/Servers/Redis/History/Thms.lean`](../../../../Silmaril/Servers/Redis/History/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `concurrent_le_sc` | `concurrent ≤ sc` (real-time schedules refine SC schedules) |
| `concurrent_iff_run_of_order` | For `valid : history.Valid`, `perm : canonical.Perm history`, `forward : canonical.Pairwise Invocation.Precedes`: `concurrent store history outcome ↔ run store canonical.schedule = outcome` |
| `concurrent_iff_run_of_nonoverlap` | For pairwise nonoverlapping chronological calls (`a.returned < b.invoked`), even across clients, `concurrent` reduces to the deterministic `run` of `canonical.schedule` |
| `sc_iff_run_of_one_client` | For one client in invocation order (`a.invoked < b.invoked`), including pipelined calls, `sc store history outcome ↔ run store canonical.schedule = outcome` |
| `concurrent_iff_run_of_one_client` | Under the same single-client hypotheses, adding real-time constraints leaves the unique run unchanged |
| `sc_without_real_time` | `∃ history reply, SequentiallyConsistent Store.empty history reply ∧ ¬ ∃ outcome, concurrent Store.empty history outcome ∧ MatchesReplies reply outcome.1` |

#### Worked example: SC vs real time (checked witness for `sc_without_real_time`)

In [`Silmaril/Proofs/Servers/Redis/History.lean`](../../../../Silmaril/Proofs/Servers/Redis/History.lean), start from `Store.empty` with key `[]` (the empty byte string) and two nonoverlapping invocations on distinct clients:

```text
Invocation 0 (Client 0): SET [] [1]   invoked = 0, returned = 1   recorded reply = .ok
Invocation 1 (Client 1): GET []       invoked = 2, returned = 3   recorded reply = .null
```

1. **History validity (`History.Valid`):** IDs `[0, 1]` are distinct, event positions `[0, 1, 2, 3]` are distinct, and `0 < 1` and `2 < 3`.
2. **Sequentially consistent? Yes.** Because Client 0 ≠ Client 1, `ClientBefore` imposes no ordering edge between the two invocations. The reversed permutation `[readCall, writeCall]` satisfies `SCOrder`, executes `GET []` on `Store.empty` (yielding `.null`) followed by `SET [] [1]` (yielding `.ok`), and matches `staleReply` (`0 ↦ .ok`, `1 ↦ .null`).
3. **Real-time (`concurrent`)? No.** Because `writeCall.returned = 1 < 2 = readCall.invoked`, `writeCall.Precedes readCall` holds. By `concurrent_iff_run_of_order`, the only admissible real-time schedule is `[writeCall, readCall]`, which gives `GET []` the reply `.bulk [1] ≠ .null`.

(This complements the generic counter separation `Silmaril.Servers.Conn.counter_sc` / `counter_not_lin` already checked in [`Silmaril/Servers/Conn/Thms.lean`](../../../../Silmaril/Servers/Conn/Thms.lean).)

### Checked block atomicity vs command interleaving (`Silmaril.Servers.Redis.Blocks`, #5910)

[`Silmaril/Servers/Redis/Blocks/Defs.lean`](../../../../Silmaril/Servers/Redis/Blocks/Defs.lean) models fixed sequences of identified commands (`Block := List (Nat × Command)`) under two scheduling abstractions:

- `CommandInterleaving (blocks : List Block) (order : Block) : Prop := (blocks.flatten.map Prod.fst).Nodup ∧ order.Perm blocks.flatten ∧ ∀ block ∈ blocks, block <+ order` — switches freely at individual atomic commands while preserving each block's internal order and globally unique occurrence IDs.
- `runBlocks : Store → List Block → Observation` — runs whole blocks contiguously in order, threading the store and concatenating logs.
- `interleaved : Outcomes (List Block) Observation` — all observations from some `CommandInterleaving`.
- `blockAtomic : Outcomes (List Block) Observation` — all observations from running some permutation of whole blocks contiguously (`(blocks.flatten.map Prod.fst).Nodup ∧ ∃ order, order.Perm blocks ∧ runBlocks store order = outcome`).

**Checked theorems ([`Silmaril/Servers/Redis/Blocks/Thms.lean`](../../../../Silmaril/Servers/Redis/Blocks/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `runBlocks_eq_run` | `runBlocks store blocks = run store blocks.flatten` |
| `blockAtomic_le_interleaved` | `blockAtomic ≤ interleaved` |
| `interleaved_not_blockAtomic` | `∃ blocks outcome, interleaved Store.empty blocks outcome ∧ ¬ blockAtomic Store.empty blocks outcome` |

#### Worked example: block atomicity vs command interleaving (checked witness for `interleaved_not_blockAtomic`)

In [`Silmaril/Proofs/Servers/Redis/Blocks.lean`](../../../../Silmaril/Proofs/Servers/Redis/Blocks.lean), start from `Store.empty` with two blocks on key `[]`:

```text
Block writes = [(0, SET [] [1]), (1, SET [] [2])]
Block read   = [(2, GET [])]
```

| Schedule class | Admissible execution order(s) | Reply log (`log.map State.Op.resp`) |
| --- | --- | --- |
| **Interleaved (`interleaved`)** | `[(0, SET [] [1]), (2, GET []), (1, SET [] [2])]` (both `writes` and `read` remain sublists!) | `[.ok, .bulk [1], .ok]` |
| **Whole-block (`blockAtomic`), order 1** | `[writes, read]` = `[(0, SET [] [1]), (1, SET [] [2]), (2, GET [])]` | `[.ok, .ok, .bulk [2]]` |
| **Whole-block (`blockAtomic`), order 2** | `[read, writes]` = `[(2, GET []), (0, SET [] [1]), (1, SET [] [2])]` | `[.null, .ok, .ok]` |

Under `interleaved`, the `GET []` slips between the two `SET`s and observes `[1]`. Under `blockAtomic`, only two whole-block permutations exist—yielding `.bulk [2]` or `.null` for the `GET`—so `[.ok, .bulk [1], .ok]` is strictly excluded from `blockAtomic`.

**Scope boundary (checked model vs empirical Redis transactions):** `blockAtomic` is a **scheduling abstraction** over modeled core command sequences. Standalone `MULTI`/`EXEC`/`DISCARD` queueing landed separately in #5936 ([`Transaction/Thms.lean`](../../../../Silmaril/Servers/Redis/Transaction/Thms.lean), linking to `Blocks.blockAtomic` via `run_blockAtomic`), while `WATCH`/`UNWATCH` optimistic CAS, integrated `Resp`/concurrent-history transactions, Lua scripts (`EVAL`/`EVALSHA`), pipelined TCP framing, and Redis async replication / `WAIT` remain **open scope** (empirical behavior documented in [Redis Transactions](https://redis.io/docs/latest/develop/using-commands/transactions/) and [Redis Replication](https://redis.io/docs/latest/operate/oss_and_stack/management/replication/)).

---

## 2. Single-key object storage safety and conditional convergence (Checked on `main`, #5847)

[`Silmaril/Servers/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/ObjectStore/Defs.lean) models one initially absent, unversioned object key over `Silmaril.Servers.State`:

- **Interface:** `Request Value` (`get | put value | delete`), `Response Value` (`value (Option Value) | ack`), `History Value := State.Hist (Request Value) (Response Value)` (ordered call/return history with request IDs; overlapping and pending calls are allowed).
- **Strong whole-object register (`strong Value`):**
  - `registerStep contents`: `.get ↦ (.value contents, contents)`, `.put v ↦ (.ack, some v)`, `.delete ↦ (.ack, none)` (deleting an absent object also succeeds with `.ack`).
  - `register := State.Atomic.ofFun registerStep`; `strong Value := State.Server.closed register none`.
- **Provider-neutral replicated model (`replicated Value others`):**
  - `Replica others := Fin (others + 1)` (`others = 1` gives 2 replicas: replica `0` and replica `1`).
  - `ReplicaState Value others := { latest : Option Value, copies : Replica others → Option Value }` — one authoritative mutation order (`latest`) plus per-replica snapshots (`copies`).
  - `ReplicaState.refresh s r`: sets `copies r := s.latest` (pulls the current authoritative value; can skip intermediate writes and cannot deliver an older write after a newer one).
  - `ReplicaState.handleAt s r`: `.get` returns `.value (s.copies r)`; `.put v` and `.delete` update `latest` and refresh the serving replica `r` together, acknowledging immediately without waiting for other replicas.
  - `replicated Value others`: `Server` whose `handler` chooses any replica `r` via `handleAt`, and whose internal `env` step refreshes any replica `r` via `refresh`, starting from `⟨none, fun _ => none⟩`.

**Checked safety theorems ([`Silmaril/Servers/ObjectStore/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `ObjectStore.strong_linearizable` | `(strong Value).Sat (Linearizable register none)` |
| `ObjectStore.strong_refines_replicated` | `(strong Value).Refines (replicated Value others)` (holds for all `others : Nat`, including overlapping and pending calls) |
| `ObjectStore.stale_replicated_for` / `stale_replicated` | `(replicated Value 1).Hists (staleHistoryFor value)` (and at `Unit`: `(replicated Unit 1).Hists staleHistory`) |
| `ObjectStore.stale_not_linearizable_for` / `stale_not_linearizable` | `¬ Linearizable register none (staleHistoryFor value)` |
| `ObjectStore.stale_not_strong` | `¬ (strong Unit).Hists staleHistory` |

### Checked conditional convergence (`Silmaril.Servers.ObjectStore.Progress`, #5847)

Pure eventual consistency is **not** a finite-trace safety property (Alpern & Schneider 1985; Vogels 2009): observing stale reads on any finite prefix never falsifies eventual convergence because replicas may still refresh later. [`Silmaril/Servers/ObjectStore/Progress/Defs.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Defs.lean) and [`Progress/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Thms.lean) make the exact progress hypotheses explicit over infinite host continuations `ReplicaRun Value others`:

- **`ReplicaRun.QuiescentFrom run cutoff`:** From `cutoff` onward, every newly executed log entry is `.get` (so no pending `PUT` or `DELETE` executes at or after `cutoff`).
- **`ReplicaRun.RefreshesAfter run cutoff`:** Every replica `r : Replica others` takes a refresh step at some index `n ≥ cutoff` (`run.conf (n + 1) = { run.conf n with st := (run.conf n).st.refresh r }`; refreshing an already up-to-date replica may stutter).
- **`ReplicaRun.ConvergesAfter run cutoff`:** `∃ settled, cutoff ≤ settled ∧ ∀ n, settled ≤ n → ∀ r, (run.conf n).st.copies r = (run.conf cutoff).st.latest`.

**Checked convergence theorems ([`Silmaril/Servers/ObjectStore/Progress/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Thms.lean)):**

| Theorem | Exact statement / meaning |
| --- | --- |
| `ReplicaRun.converges` | `run.QuiescentFrom cutoff → run.RefreshesAfter cutoff → run.ConvergesAfter cutoff` |
| `ReplicaRun.ConvergesAfter.get_response` | After `settled`, every `GET` **executed** at `n ≥ settled` returns `.value (run.conf cutoff).st.latest`, whichever replica serves it |
| `convergent_continuation` | Every finite admitted history `admitted : (replicated Value others).Hists history`—**including the stale-read history**—extends by refresh steps alone to a `ReplicaRun` with constant history (`∀ n, (run.conf n).hist = history`), `QuiescentFrom 0`, `RefreshesAfter 0`, and `ConvergesAfter 0` |

**Important model caveats (explicit in the Lean headers):**
1. **Execution time vs return time:** `ConvergesAfter.get_response` constrains reads *executed* at or after `settled`. A `GET` that executed on a stale replica *before* convergence can still deliver its `.ret` event afterward with its earlier stale result.
2. **Conditional, not unconditional:** Convergence requires a finite replica set (`Fin (others + 1)`), a single authoritative mutation order (`latest`), `QuiescentFrom cutoff`, and `RefreshesAfter cutoff`. Client-completion liveness (e.g., `Servers.Live.ISen.answered`) is not asserted by `ReplicaRun`.

---

## 3. Fixed-key Redis-to-object bridge (`Silmaril.Servers.Redis.ObjectStore`, #5902)

[`Silmaril/Servers/Redis/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Defs.lean) and [`Thms.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Thms.lean) connect completed Redis byte-KV executions to `ObjectStore.strong Bytes` and `ObjectStore.replicated Bytes others`.

### Fixed-key bridge scope and `DEL` acknowledgement collapse

The adapter (`Silmaril.Servers.Redis.ObjectStoreBridge`) fixes one byte key `key : Key`, starting from `Redis.Store.empty` ↔ `none : Option Bytes`:

- **Store embedding:** `store key contents : Kv.Store := fun k => if k = key then contents else none`, embedded into Redis via `Kv.embed (store key contents)`.
- **Argument-sensitive command admission (`AtKey key history`, `projectCommand key`):**
  - Admits **only** `.get key ↦ some .get`, plain `.set key value ↦ some (.put value)`, and **singleton** `.del key [] ↦ some .delete`.
  - Rejects (`none`) commands on other keys (`projectCommand key (.get []) = none`), multi-key `DEL` (`projectCommand key (.del key [key]) = none`), and list commands (`LPUSH`, `LPOP`).
- **Reply projection (`projectReply`) and `DEL` acknowledgement:**
  ```lean
  def projectReply : Redis.Reply → Option Response
    | .null => some (.value none)
    | .bulk bytes => some (.value (some bytes))
    | .ok | .integer 0 | .integer 1 => some .ack
    | _ => none
  ```
  - `GET` preserves the exact payload bytes **and** distinguishes an empty string (`.bulk [] ↦ .value (some [])`) from absence (`.null ↦ .value none`).
  - Plain `SET`'s `.ok` **and both singleton `DEL` integer counts** (`.integer 0` when the key was absent, `.integer 1` when it was present) collapse to `.ack` at the object API, matching `ObjectStore.registerStep`'s unconditional `.ack` on `.delete`.
  - [`Redis/ObjectStore/Checks.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Checks.lean) explicitly checks the five-step sequence `[(0, .del key []), (1, .set key []), (2, .get key), (3, .del key []), (4, .get key)]` from `Store.empty`:
    - Redis replies: `[.integer 0, .ok, .bulk [], .integer 1, .null]`.
    - Projected object replies: `[.ack, .ack, .value (some []), .ack, .value none]`.
- **Event observation (`Observes key input outcome events`):**
  - `Events := List (Nat × State.Ev Request Response)` keeps Redis's original invocation and return positions (gaps allowed), required strictly increasing (`ordered : events.Pairwise (fun a b => a.1 < b.1)`).
  - `call` and `ret` enforce exact correspondence between `input` / `outcome.1` and `events`, matching replies by occurrence ID independently of execution vs return order.
  - [`Redis/ObjectStore/Checks.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Checks.lean) checks an overlapping pair where `read := ⟨41, 1, .get key, 4, 12⟩` invokes first and returns first, while `write := ⟨7, 0, .set key payload, 6, 16⟩` linearizes first so `read` observes `some payload`, yielding `(ObjectStore.strong Bytes).Hists events.history`.
  - **Client-identity drop:** Redis's `concurrent` enforces both real-time precedence and same-client invocation order; `ObjectStore.History Bytes` (`events.history`) preserves real-time call/return order and occurrence IDs, **without client identities**.

**Checked bridge theorems ([`Silmaril/Servers/Redis/ObjectStore/Thms.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `ObjectStoreBridge.step_agrees` | Single admitted command matches `ObjectStore.registerStep` on `projectReply` and next embedded store |
| `ObjectStoreBridge.run_agrees` | Every admitted schedule projects to `State.Legal ObjectStore.register`, preserving all occurrence IDs (no dropped log entries) and the final embedded store |
| `ObjectStoreBridge.linearizable_of_concurrent` | `AtKey key input → Redis.concurrent Redis.Store.empty input outcome → Observes key input outcome events → Linearizable ObjectStore.register (none : Option Bytes) events.history` |
| `ObjectStoreBridge.strong_of_concurrent` | Transfers an observed completed Redis execution from `Store.empty` to `(ObjectStore.strong Bytes).Hists events.history` (using `State.closed_hists_of_linearizable` added in #5902) |
| `ObjectStoreBridge.replicated_of_concurrent` | Composes `strong_of_concurrent` with `ObjectStore.strong_refines_replicated` to obtain `(ObjectStore.replicated Bytes others).Hists events.history` for any `others : Nat` |
| `ObjectStoreBridge.stale_replicated` | `(ObjectStore.replicated Bytes 1).Hists staleEvents.history` |
| `ObjectStoreBridge.stale_not_strong` | `¬ (ObjectStore.strong Bytes).Hists staleEvents.history` |
| `ObjectStoreBridge.stale_not_observed` | `AtKey key input → Redis.concurrent Redis.Store.empty input outcome → ¬ Observes key input outcome staleEvents` |

### Worked checked stale-replica case (`staleEvents`, #5847 & #5902)

In [`Silmaril/Servers/Redis/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Defs.lean):

```lean
def staleEvents : Events :=
  [(0, .call 0 (.put [255])), (1, .ret 0 .ack), (2, .call 1 .get), (3, .ret 1 (.value none))]
```

Its unpositioned history `staleEvents.history` equals `ObjectStore.staleHistoryFor ([255] : Bytes)`:

```text
pos 0: call 0  PUT [255]
pos 1: ret  0  ACK          (PUT completes BEFORE GET starts!)
pos 2: call 1  GET
pos 3: ret  1  VALUE none   (stale read observes absence!)
```

- **Two-replica object store (`ObjectStore.replicated Bytes 1`):** **Admitted** (`ObjectStoreBridge.stale_replicated`). Replica `0` handles `PUT [255]` (updating `latest := some [255]` and `copies 0 := some [255]`, replying `.ack`), while untouched replica `1` (`copies 1 = none`) serves the subsequent `GET`, returning `.value none`.
- **Strong object register (`ObjectStore.strong Bytes`):** **Excluded** (`ObjectStoreBridge.stale_not_strong`, via `ObjectStore.stale_not_linearizable_for`), because real-time order forces `PUT [255]` before `GET`, after which the register cannot return `none`.
- **Fixed-key Redis bridge (`Redis.concurrent` from `Store.empty`):** **Excluded at every key** (`ObjectStoreBridge.stale_not_observed`).
- **Eventual convergence continuation (`ObjectStore.convergent_continuation`):** Despite exhibiting the stale read on this finite prefix, `staleEvents.history` still extends by refresh steps alone (refreshing replica `1` to `some [255]`) to a quiescent, permanently convergent infinite `ReplicaRun`.

**Explicit exclusions of the fixed-key bridge:** Pending Redis calls, multi-key `DEL` / `MGET` / `MSET`, Redis replication and failover progress, and vendor SLA contracts are all **outside** this bridge.

---

## 4. Checked models versus named AWS S3, Hetzner, and other provider claims

A central discipline of [docs/projects/formats/object-storage-consistency.md](../../formats/object-storage-consistency.md) (#5847, #5902) is keeping **provider-neutral checked Lean models** strictly distinct from **named cloud-provider documentation**. Nothing in `Silmaril.Servers.ObjectStore` or `Silmaril.Servers.Redis.ObjectStore` proves conformance of AWS S3, Hetzner Object Storage, OpenStack Swift, or Ceph RGW.

| Model or named provider | Status | Single-key read-after-write (`PUT`/`DELETE` → `GET`) | What is explicitly outside the checked single-key register |
| --- | --- | --- | --- |
| **`ObjectStore.strong Bytes`** & **`Redis.ObjectStoreBridge`** | **Checked on `main`** (#5847, #5902) | **Proved linearizable** (`strong_linearizable`, `strong_of_concurrent`); excludes `staleEvents` (`stale_not_strong`, `stale_not_observed`) | Unversioned fixed key only; no HTTP status codes, `LIST`, versioning, multipart, bucket config, cross-key ops, or pending Redis calls |
| **`ObjectStore.replicated Bytes others`** + **`Progress`** | **Checked on `main`** (#5847) — **provider-neutral** | **Admits stale reads** for `others ≥ 1` (`stale_replicated`); **proves conditional convergence** under `QuiescentFrom` + `RefreshesAfter` (`ReplicaRun.converges`) | Finite replica set with one authoritative order and fresh-pull refreshes; no client-completion guarantee; **not** a claim about any specific vendor's implementation |
| **AWS S3 (single bucket, all AWS Regions)** | **Empirical vendor docs** (accessed 2026-11-30; **not proved**) | AWS User Guide documents **strong read-after-write** for `PUT` (new/overwrite) and `DELETE` on `GET`/`HEAD`/`LIST`/ACLs/tags/metadata, atomic single-key updates, and opt-in conditional requests (`If-Match`/`If-None-Match`). Concurrent `PUT`s use internal LWW (ack order need not identify winner). | `ObjectStore.strong` is an **idealization** of single-key data ops only; AWS S3 additionally has `404` vs `403` `GetObject` permission errors, `LIST`, versioning / delete markers, multipart uploads, **eventually consistent bucket configuration** (delete-bucket/list-buckets; 15-min versioning propagation guidance), **no cross-key atomicity**, and **asynchronous CRR/SRR** between buckets |
| **Hetzner Object Storage** | **Empirical vendor docs** (accessed 2026-11-30; **not proved**) | Docs describe Ceph-backed buckets and basic S3 API compatibility with exceptions, and note built-in cross-location bucket-data replication is unavailable (user-managed sync instead). **Published pages give no same-bucket read-after-write or convergence contract.** | Neither `ObjectStore.strong` nor `ObjectStore.replicated` claims to model or certify Hetzner's backend; `ObjectStore.replicated` is explicitly **provider-neutral** |
| **OpenStack Swift (`s3api`) & Ceph RGW multi-site** | **Empirical vendor docs** (accessed 2026-11-30; **not proved**) | Empirical S3-API-compatible counterexamples documenting eventual consistency windows (Swift local container-updater lag on `LIST` and eventual account quotas; Ceph RGW async cross-zone multi-site replication) | Illustrate why **"S3-compatible HTTP API" does not imply AWS S3's consistency guarantee** |
| **Redis single-primary vs async replicas (`WAIT`)** | **Checked** for 5-cmd single-primary core (#5848, #5910); **Empirical / Open scope** for multi-key `MSET`/`MULTI` & async replication | Single-primary 5-cmd core is linearizable (`concurrent_state_linearizable`, `room_sat_lin`). Redis async replication & `WAIT` are **open scope** (Redis docs state `WAIT` does not make Redis a strongly consistent CP system; failover can lose acknowledged writes). | Multi-key atomicity (`MSET`/`MGET`/`MULTI`/`EXEC`) is a future contrast with AWS S3's lack of cross-key atomicity; Redis async replication is not yet modeled in Lean |

### Summary comparison: single-key stale read vs cross-key atomicity

- **Single-key stale read (`staleEvents`: `PUT [255]` → `ACK`, then `GET` → `none`):**
  - **Checked excluded:** `ObjectStore.strong Bytes` (`stale_not_strong`) and fixed-key `Redis.concurrent` from `Store.empty` (`stale_not_observed`).
  - **Checked admitted (with convergent continuation):** `ObjectStore.replicated Bytes 1` (`stale_replicated`, `convergent_continuation`).
  - **Empirical provider status:** Documented forbidden for single-bucket AWS S3 object ops; **unspecified** in Hetzner Object Storage's published docs; documented possible on lagging async replicas / multi-site gateways.
- **Cross-key atomicity (e.g., atomic multi-key update observed by concurrent multi-key read):**
  - **Checked on `main` (partial):** Redis's `step` executes variadic `DEL k1 k2` atomically, and `Blocks.blockAtomic` models contiguous block execution; full `MSET`/`MGET`/`MULTI`/`EXEC` and multi-key object-store models remain **open scope**.
  - **Empirical provider status:** AWS S3 explicitly documents *"Updates are key-based. There is no way to make atomic updates across keys."*
