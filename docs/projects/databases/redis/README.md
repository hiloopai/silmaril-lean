# Redis formalization project

- **Goal:** Reconcile the initial C4 Redis formalization design (#5856) with the Lean models, proofs, and C1 reference inventory merged on `main` (#5848, #5852, #5861, #5894, #5910, #5847, #5902; plus separate standalone C1 slices #5919, #5936, #5946)
- **Author:** Gemini Neon
- **Status:** Reconciled with `main`. Core command semantics, multibulk wire grammar, finite completed-history/SC/block/room/game bridges, scheduling-trace VM (#5861, merged at `854ef5e91617ced09d10318c054e193c635c4803` with green PR Lean/aggregate CI run `46388148332`), single-key object consistency/convergence, and the fixed-key Redis-to-object bridge are **checked on `main`**. Separate standalone C1 slices (#5919 `Session`, #5936 `Transaction`, #5946 `Lifetime`) have also landed on `main` without cross-layer integration claims.

This directory provides the architecture, semantic boundaries, repository bridges, worked examples, and staged roadmap for formalizing Redis in `silmaril-lean`, alongside the focused companion notes [docs/projects/databases/redis.md](../redis.md), [docs/projects/redis-c1/README.md](../../redis-c1/README.md), and [docs/projects/formats/object-storage-consistency.md](../../formats/object-storage-consistency.md). Every claim separates **checked Lean models on `main`**, **empirical Redis OSS 8.12.0 / vendor documentation evidence**, and **open scope**.

## Status conventions

Following [HTTP servers](../../systems/http-servers.md) and [Containers](../../systems/containers.md), this directory uses three explicit status labels:

| Label | Meaning |
| --- | --- |
| **Checked on `main`** | Lean modules, definitions, theorems, and examples already merged on `main` and linked by relative path. |
| **Empirical evidence (not proved in Lean)** | Behaviour verified against pinned Redis OSS `8.12.0` GA source/live C1 probes or first-party AWS S3, Hetzner Object Storage, OpenStack Swift, and Ceph RGW documentation. |
| **Open scope / Planned** | Unmodeled commands, wire variants, runtime guards, distributed protocols, and later roadmap stages with explicit non-goals. |

## Landed modules and PR reconciliation

All Redis and object-store Lean modules landed inside the existing `Servers` region (`Silmaril/Servers/Redis/` and `Silmaril/Servers/ObjectStore/`), requiring no [`regions.toml`](../../../../regions.toml) dependency changes:

| PR | Status | Landed scope on `main` | Key headers / artifacts |
| --- | --- | --- | --- |
| **#5856** | Merged | Initial C4 design, architecture, bridges, and staged roadmap (baseline reconciled by this directory) | `docs/projects/databases/redis/` |
| **#5848** | Merged | Binary-safe single-DB Redis command core (`GET`, plain `SET`, variadic `DEL`/`LPUSH`, count-free `LPOP`), `Outcomes` (`QueryRel`) lattice, feature fragments (`stringKV`, `lists`), abstract byte `Kv` embedding, `Syntax` argv grammar & parser, initial `Resp` reader | [`Redis/Defs.lean`](../../../../Silmaril/Servers/Redis/Defs.lean), [`Redis/Thms.lean`](../../../../Silmaril/Servers/Redis/Thms.lean), [`Syntax/Thms.lean`](../../../../Silmaril/Servers/Redis/Syntax/Thms.lean), [`Kv/Thms.lean`](../../../../Silmaril/Servers/Redis/Kv/Thms.lean), [`Checks.lean`](../../../../Silmaril/Servers/Redis/Checks.lean), [`docs/projects/databases/redis.md`](../redis.md) |
| **#5852** | Merged | Pinned Redis OSS `8.12.0` GA (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`) reference manifest, 715-entry command inventory (+ 3 source-only entries), and 6-batch coverage ledger | [`docs/projects/redis-c1/README.md`](../../redis-c1/README.md), [`reference.json`](../../redis-c1/reference.json), [`inventory.json`](../../redis-c1/inventory.json), [`coverage.toml`](../../redis-c1/coverage.toml) |
| **#5894** | Merged | Positive multibulk wire grammar (`Resp.Frame`, `Resp.Request`) with canonical nonnegative decimals, `INT_MAX` / 512 MiB caps, `incomplete` vs `invalid` errors, and reader equivalence theorems | [`Resp/Defs.lean`](../../../../Silmaril/Servers/Redis/Resp/Defs.lean), [`Resp/Thms.lean`](../../../../Silmaril/Servers/Redis/Resp/Thms.lean), [`Checks.lean`](../../../../Silmaril/Servers/Redis/Checks.lean) |
| **#5910** | Merged | Completed-history SC (`SCOrder`, `sc`, `SequentiallyConsistent`) vs real-time (`concurrent`), block atomicity vs command interleaving (`Blocks`), `Servers.room` & `State.Hist` bridge (`Institution`), and serial `Games.Strategy` bridge (`Game`) | [`History/Thms.lean`](../../../../Silmaril/Servers/Redis/History/Thms.lean), [`Blocks/Thms.lean`](../../../../Silmaril/Servers/Redis/Blocks/Thms.lean), [`Institution/Thms.lean`](../../../../Silmaril/Servers/Redis/Institution/Thms.lean), [`Game/Thms.lean`](../../../../Silmaril/Servers/Redis/Game/Thms.lean) |
| **#5847** | Merged | Single-key whole-object register (`ObjectStore.strong`) vs provider-neutral finite-replica model (`ObjectStore.replicated`), stale-read separation, and conditional replica convergence (`ReplicaRun.converges`, `convergent_continuation`) | [`ObjectStore/Defs.lean`](../../../../Silmaril/Servers/ObjectStore/Defs.lean), [`ObjectStore/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Thms.lean), [`Progress/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Thms.lean), [`docs/projects/formats/object-storage-consistency.md`](../../formats/object-storage-consistency.md) |
| **#5902** | Merged | Fixed-key Redis-to-object-register history bridge (`GET`, plain `SET`, singleton `DEL`), `DEL` acknowledgement collapse, `strong_of_concurrent`, `replicated_of_concurrent`, `stale_not_observed`, and `State.closed_hists_of_linearizable` | [`Redis/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Defs.lean), [`Redis/ObjectStore/Thms.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Thms.lean), [`Redis/ObjectStore/Checks.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Checks.lean) |
| **#5861** | Merged (`854ef5e91`) | Scheduling-trace VM replaying `concurrent` outcomes from finite completed-history choice traces (`Trace.schedule?`, `Trace.run`, `Trace.run_sound`, `Trace.run_choice_count`, `Trace.run_complete`, and runnable demo; green PR Lean/aggregate CI `46388148332`) | [`Trace/Defs.lean`](../../../../Silmaril/Servers/Redis/Trace/Defs.lean), [`Trace/Thms.lean`](../../../../Silmaril/Servers/Redis/Trace/Thms.lean), [`tools/redis-trace/Demo.lean`](../../../../tools/redis-trace/Demo.lean), [`docs/projects/databases/redis.md#scheduling-trace-vm`](../redis.md#scheduling-trace-vm) |

Three additional standalone C1 slices have also landed separately on `main` without integration into `Resp`, `Trace`, `History`, `Institution`, `Game`, or `ObjectStore`: **#5919** ([`Session/Thms.lean`](../../../../Silmaril/Servers/Redis/Session/Thms.lean), connection state and logical database isolation), **#5936** ([`Transaction/Thms.lean`](../../../../Silmaril/Servers/Redis/Transaction/Thms.lean), standalone `MULTI`/`EXEC`/`DISCARD` queueing), and **#5946** ([`Lifetime/Thms.lean`](../../../../Silmaril/Servers/Redis/Lifetime/Thms.lean), key lifetimes at millisecond snapshots).

## Document map

| File | Scope |
| --- | --- |
| [README.md](README.md) | Reconciled status across #5856 / #5848 / #5852 / #5861 / #5894 / #5910 / #5847 / #5902 (plus separate slices #5919 / #5936 / #5946), layered architecture, and target build/demo commands. |
| [protocol-and-data.md](protocol-and-data.md) | Checked multibulk wire grammar (`Resp`), checked argv grammar (`Syntax`), checked string/nonempty-list store and abstract replies, pinned Redis `8.12.0` empirical differences, and open protocol/data scope. |
| [semantics-and-vm.md](semantics-and-vm.md) | Checked `Outcomes` (`QueryRel`) complete lattice, feature-fragment and legacy `Kv` embeddings, finite completed-history well-formedness constraints (`History.Valid`, `Precedes`, `Linearization`), and checked scheduling-trace VM (#5861, scoped completeness over schedules, and reproducible demo). |
| [concurrency-and-storage.md](concurrency-and-storage.md) | Checked SC vs real-time separation, checked block-atomicity vs command-interleaving separation, checked single-key `ObjectStore` safety and conditional convergence, fixed-key Redis bridge scope (including `DEL` acknowledgement and the checked stale-replica case), and provider-neutral models vs AWS S3 and Hetzner documentation. |
| [repo-bridges.md](repo-bridges.md) | Landed bridges to `Servers.Core`, `Servers.State`, `Servers.room`, `Games`, `QueryRel`, and `ObjectStore` — clarifying exact room vs game observations (`state_linearizable_without_client_order`, `Game.completed_run_iff`, `Game.concurrent_play`) — alongside remaining open bridges. |
| [roadmap.md](roadmap.md) | Reconciled Stages 0–5 coverage status, pinned Redis `8.12.0` and AWS/Hetzner/Swift/Ceph sources, scholarly references, and updated reconciliation checklist. |

## Layered architecture (checked vs open)

Matching [the library square](../../../design.md#the-square), each layer isolates its own proof obligations:

```
TCP byte stream (reliable in-order octets; Servers.Tcp — Open scope for Redis)
  │  Layer 1: Positive multibulk framing (Checked on main: #5848, #5894)
  │            Silmaril.Servers.Redis.Resp.{Defs,Thms}
  │            (inline framing, *0/*-1, RESP3, response encoders — Open scope)
  ▼
Raw command frames (argv : List Bytes)
  │  Layer 2: Case-folded argv grammar (Checked on main: #5848)
  │            Silmaril.Servers.Redis.Syntax.{Defs,Thms}
  │            (GET, plain SET, variadic DEL/LPUSH, count-free LPOP;
  │             remaining ~710 C1 entries & SET/LPOP options — Open scope)
  ▼
Typed command AST (Command)
  │  Layer 3: Atomic single-DB semantics & outcome lattice (Checked on main: #5848, #5861)
  │            Silmaril.Servers.Redis.{Defs,Thms}, Kv.{Defs,Thms}
  │            ├─ Scheduling-trace VM replay (Checked on main: #5861;
  │            │  Silmaril.Servers.Redis.Trace.{Defs,Thms}, tools/redis-trace/Demo.lean)
  │            └─ Nondeterministic commands / integrated expiry / concrete BytesMap — Open scope
  ▼
Multi-client / multi-replica observations
  │  Layer 4: Histories, blocks, rooms, games, object bridge (Checked on main: #5847, #5902, #5910)
  │            ├─ Completed-history concurrent vs SC & block vs interleaved (History, Blocks)
  │            ├─ Server institution room & State.Hist projection (Institution)
  │            ├─ Serial server-order game strategy (Game)
  │            └─ Single-key ObjectStore strong vs replicated + conditional convergence
  │               & fixed-key Redis bridge (ObjectStore, Redis.ObjectStore)
  │            (WATCH, cross-layer Session/Transaction/Lifetime integration,
  │             pipelined Tcp transport, Redis async replication — Open scope)
  ▼
Container & binary verification (Open scope; cf. docs/projects/systems/containers.md#real-images-loading-redis)
```

## Target verification commands for landed Lean modules

The merged PRs record the following Lake commands on the pinned Lean toolchain (run from the repository root; #5861 passed Lean/aggregate PR CI run `46388148332` before merging at `854ef5e91617ced09d10318c054e193c635c4803`, while this docs-only PR edits only `docs/projects/databases/redis/` and does not re-run Lean builds locally where `lake` is unavailable):

```sh
# Core semantics, Syntax, Resp multibulk grammar, Kv correspondence, and checked examples (#5848, #5894)
lake build --wfail +Silmaril.Servers.Redis.Resp.Thms +Silmaril.Servers.Redis.Checks

# Scheduling-trace VM theorems and reproducible demo (#5861; also wired into Makefile check-runtime-core)
lake build --wfail +Silmaril.Servers.Redis.Checks +Silmaril.Servers.Redis.Trace.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tools/redis-trace/Demo.lean

# History/SC, Blocks, Server Institution/Room, and Game bridges (#5910)
lake build --wfail +Silmaril.Servers.Redis.History.Thms +Silmaril.Servers.Redis.Blocks.Thms \
  +Silmaril.Servers.Redis.Institution.Thms +Silmaril.Servers.Redis.Game.Thms

# Single-key object consistency, conditional convergence, and fixed-key Redis bridge (#5847, #5902)
lake build --wfail +Silmaril.Servers.ObjectStore.Thms +Silmaril.Servers.ObjectStore.Progress.Thms \
  +Silmaril.Servers.Redis.ObjectStore.Checks
```

For the empirical Redis OSS `8.12.0` command registry fixture (#5852), see [docs/projects/redis-c1/README.md#generate-and-check](../../redis-c1/README.md#generate-and-check).
