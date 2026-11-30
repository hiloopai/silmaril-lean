# Redis formalization project

- **Goal:** C4 (initial project documentation and formalization design)
- **Author:** Gemini 4 Neon
- **Status:** Design and roadmap only. No Redis Lean modules, proofs, or verification commands have landed on `main` yet.

This directory documents the design, semantic boundaries, repository bridges, and staged roadmap for formalizing Redis in `silmaril-lean`. It sits alongside three concurrent workstreams—the first Lean slice, the reference coverage inventory, and the S3/eventual storage comparison—and separates what is **existing and checked on `main`** from what is **proposed** so each section can be reconciled cleanly once those pull requests land.

## Status conventions

Following [HTTP servers](../http-servers.md) and [Containers](../containers.md), this directory uses four explicit status labels:

| Label | Meaning |
| --- | --- |
| **Existing (checked on `main`)** | Modules, definitions, rooms, institutions, or theorems already present in this repository and linked by relative path. |
| **Proposed** | Interfaces, module shapes, and bridge obligations designed here for upcoming PRs; no Lean code or theorem names are claimed. |
| **Planned** | Later stages of the roadmap, with explicit dependencies and non-goals. |
| **First-party empirical evidence** | Behaviour verified against pinned upstream sources (e.g., Redis `8.12.0` source, official Redis docs, AWS S3 User Guide, OpenStack Swift / Ceph RGW docs), not yet proved in Lean. |

Nothing in this directory claims a completed Redis theorem, a proved Redis binary, or a checked `lake build` target for Redis. Every proposed symbol shape is marked as a **Proposed interface** to be replaced with actual module paths and declarations upon reconciliation.

## Document map

| File | Scope |
| --- | --- |
| [README.md](README.md) | Overview, architecture layers, status boundaries, and reconciliation guide for concurrent PRs. |
| [protocol-and-data.md](protocol-and-data.md) | Three-layer wire pipeline (**RESP byte framing vs argv grammar vs typed AST**) and the **typed data model and reply algebra** (`WRONGTYPE`, missing-key polymorphism, Int64 string encoding, empty-container deletion, RESP2 vs RESP3 projections), with worked examples. |
| [semantics-and-vm.md](semantics-and-vm.md) | **Outcome-relation shapes**, the **inclusion lattice vs mixed API sequences**, and **finite choice-trace VM soundness and existential completeness** (without enumerating all result values), with worked examples. |
| [concurrency-and-storage.md](concurrency-and-storage.md) | **Single-thread command execution, atomic granularity, and SC vs linearizability** (`MULTI`/`EXEC`, `WATCH`, pipelining, `bio`/`io-threads`), plus **eventual consistency as liveness under assumptions** and **scoped AWS S3 vs generic weaker object storage**, with comparative traces. |
| [repo-bridges.md](repo-bridges.md) | Inspection of **existing rooms, institutions, game semantics, and adjacent parser/operational semantics** on `main`, paired with clearly labeled **Proposed bridges** and proof obligations. |
| [roadmap.md](roadmap.md) | **Staged coverage plan** (Stages 0–5), primary first-party sources and scholarly references, and the per-workstream reconciliation checklist. |

## Layered architecture

The formalization separates wire transport, command syntax, abstract store semantics, executable replay, and concurrency/storage models so that each layer can be proved and audited independently (matching [the library square](../../design.md#the-square)):

```
TCP byte stream (reliable in-order octets; cf. Silmaril.Servers.Tcp)
  │  Layer 1: RESP2/RESP3 & inline byte framing (incomplete vs malformed kept apart)
  ▼
Raw command frames (argv : List ByteArray)
  │  Layer 2: Command / option argv grammar (arity, keywords, flag conflicts)
  ▼
Typed command AST (Proposed: validated command terms)
  │  Layer 3: Single-command outcome relation on typed store + metadata
  │            ├─ Deterministic core vs relational nondeterminism (SPOP, RANDOMKEY, TTL, SCAN)
  │            └─ Finite choice-trace VM (soundness + existential completeness)
  ▼
Multi-client / multi-node observations
  │  Layer 4: Server traces & consistency profiles
  │            ├─ Single-primary atomic handler → linearizable (Servers.Core / Conn)
  │            ├─ Pipelining per connection → in-order, non-atomic across commands
  │            ├─ Async replication / eventual storage → safety + liveness under assumptions
  │            └─ Scoped AWS S3 vs generic weaker S3-compatible object storage
  ▼
Container & binary verification (future; cf. docs/projects/containers.md#real-images-loading-redis)
```

## What already exists on `main` vs what is proposed

No `Silmaril/Redis` or `Silmaril/Servers/Redis` modules exist on `main` today. What already exists is a substantial set of generic semantic, server, game, parsing, operational, and container frameworks that Redis can reuse without inventing competing cores:

- **Server institution, traces, linearizability, SC, liveness, and TCP readings (Existing):** `Silmaril.Servers.Core` ([Defs](../../../Silmaril/Servers/Core/Defs.lean), [Thms](../../../Silmaril/Servers/Core/Thms.lean)), `Silmaril.Servers.Conn` ([Defs](../../../Silmaril/Servers/Conn/Defs.lean)), `Silmaril.Servers.Live` ([Defs](../../../Silmaril/Servers/Live/Defs.lean)), `Silmaril.Servers.State` ([Defs](../../../Silmaril/Servers/State/Defs.lean)), `Silmaril.Servers.Tcp` ([Defs](../../../Silmaril/Servers/Tcp/Defs.lean)), and the registered room `servers.room` ([Nodes/Servers](../../../Silmaril/LogicGraph/Nodes/Servers/Defs.lean)).
- **Game semantics and institutions (Existing):** `Silmaril.Games` ([guide](../games.md), [Institution](../../../Silmaril/Games/Institution/Defs.lean), [DInstitution](../../../Silmaril/Games/DInstitution/Defs.lean)) and registered `games.g_inst`, `games.g_inst_ref`, `games.dg_inst` ([Nodes/Games](../../../Silmaril/LogicGraph/Nodes/Games/Defs.lean)).
- **Operational semantics, UB/policy lattice, and oracle fuel (Existing):** `Silmaril.Semantics.Operational` ([Policy](../../../Silmaril/Semantics/Operational/Policy/Defs.lean), [Program](../../../Silmaril/Semantics/Operational/Program/Defs.lean), [Determinism](../../../Silmaril/Semantics/Operational/Determinism/Defs.lean), [Fuel](../../../Silmaril/Semantics/Operational/Determinism/Fuel/Defs.lean), [Execution](../../../Silmaril/Semantics/Operational/Execution.lean), [Projection](../../../Silmaril/Semantics/Operational/Projection/Defs.lean)) and `Silmaril.Logic.Operational` ([Defs](../../../Silmaril/Logic/Operational/Defs.lean)).
- **Adjacent byte parsers, format languages, stream acceptors, and argv grammars (Existing):** `Silmaril.Parse.ByteParse` ([Defs](../../../Silmaril/Parse/ByteParse/Defs.lean)), `Silmaril.Formats` ([guide](../format-languages.md)), `Silmaril.Semantics.Streams` / `Tokens` / `Acceptors` ([guide](../stream-languages.md)), and `Silmaril.Cli` ([guide](../cli.md), [Args](../../../Silmaril/Cli/Args/Defs.lean)).
- **Kernel-friendly byte maps (Existing):** `Silmaril.Data.BytesTrie` (`BytesMap`, [guide](../finmaps.md), [Defs](../../../Silmaril/Data/BytesTrie/Defs.lean)).
- **Container Redis roadmap (Existing design note):** [Containers — Real images: loading Redis](../containers.md#real-images-loading-redis) already records the OCI/ELF/LPS obligations and explicitly notes that `redis-server` spawns background threads, breaking `seqPolicy` `wlp`.

See [repo-bridges.md](repo-bridges.md) for the full inventory and every **Proposed bridge**.

## Reconciliation guide for concurrent tasks

Three concurrent tasks are producing code and analyses that will plug directly into this documentation. Each target section below is structured so reconciliation requires replacing only clearly marked **Proposed** placeholders with actual module paths, declaration names, and verified check commands:

| Concurrent workstream | Sections ready to update | Concrete items to fill in once landed |
| --- | --- | --- |
| **First Lean slice** | [README.md](README.md#what-already-exists-on-main-vs-what-is-proposed), [protocol-and-data.md](protocol-and-data.md#reconciliation-hooks), [semantics-and-vm.md](semantics-and-vm.md#reconciliation-hooks), [roadmap.md](roadmap.md#stage-0-core-slice-bootstrap) | Actual region/module paths (and any [`regions.toml`](../../../regions.toml) update), real Lean type/function/theorem names, exact `lake build --wfail` and `make check` commands, and axiom audit results. |
| **Reference coverage inventory** | [protocol-and-data.md](protocol-and-data.md#2-typed-data-model-and-replies), [roadmap.md](roadmap.md#1-staged-coverage-plan), [roadmap.md](roadmap.md#3-reconciliation-checklist) | Pinned Redis version/command-table manifest, per-command status rows (Defined / Proved / Tested / Planned), and cross-links to the inventory artifact. |
| **S3 / eventual storage comparison** | [concurrency-and-storage.md](concurrency-and-storage.md#2-eventual-consistency-as-liveness-under-assumptions), [concurrency-and-storage.md](concurrency-and-storage.md#3-scoped-aws-s3-vs-generic-weaker-object-storage), [repo-bridges.md](repo-bridges.md#2-proposed-bridges-not-yet-implemented) | Concrete Lean consistency-profile module names, trace-inclusion / separation witnesses between Redis, scoped AWS S3, and weak object storage, and any new registered rooms/institutions. |

## Verification of this documentation PR

This PR modifies documentation under `docs/projects/redis/` only:

- No Lean files, `regions.toml`, `lakefile.toml`, or `Makefile` targets are changed.
- Every relative link to an existing repository file is checked against the working tree, and every proposed bridge or interface is labeled **Proposed** without invented theorem names.
- All empirical claims about Redis, AWS S3, OpenStack Swift, and Ceph RGW cite verified first-party sources in [roadmap.md](roadmap.md#2-first-party-sources-and-scholarly-references).
