# Repository audit and proposed bridges

Before proposing any new abstractions for Redis, we inspected the rooms, institutions, game semantics, parser frameworks, operational semantics, and container models already checked on `main`. Every file link in the **Existing** tables points to a checked module in this repository. Every Redis connection is explicitly labeled **Proposed bridge**; none of those bridges exists on `main` yet.

## 1. Existing rooms, institutions, and semantic infrastructure on `main`

### Registered rooms and institutions (`Silmaril.LogicGraph`)

The logic graph ([docs/projects/logic-graph.md](../logic-graph.md)) registers Lean-checked institutions and rooms in `Silmaril/LogicGraph/Nodes/`. The directly relevant existing entries are:

| Registered ID | Lean declaration | Registration file | What it models |
| --- | --- | --- | --- |
| `servers.room` | `Silmaril.Servers.room` (`Servers.inst : Sig ⥤ Room`) | [`Nodes/Servers/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Servers/Defs.lean) | Platform-neutral request/response trace servers (`Req`, `Resp`, `ReqId`, `Trace`, `Sen`, `Model`, `Hom`). |
| `games.g_inst`, `games.g_inst_ref`, `games.g_inst.room`, `games.g_inst.room_ref` | `Silmaril.Games.GInst`, `GInstRef` | [`Nodes/Games/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Games/Defs.lean) | Finite-play component games `E ↠ F` (`Strategy`, refinement as play inclusion, lens-like morphisms, copycat/handler composition). |
| `games.dg_inst`, `games.dg_inst.room` | `Silmaril.Games.DGInst` | [`Nodes/Games/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Games/Defs.lean) | Divergence-observing and infinite-play strategies (`DStrategy`), with comorphism `GInst.toDGInst`. |
| `containers.behaviour`, `containers.behaviour.room` | `Silmaril.Containers.Inst.bundled`, `.room` | [`Nodes/Containers/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Containers/Defs.lean) | Pluggable container runtime models (`Beh`, `Stop`, `UB`, `vpre`/`wlp`/`wp`, profiles, enforcement). |
| `cli.institution.room` | `Silmaril.Cli.Institution.room` | [`Nodes/Cli/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Cli/Defs.lean) | Command-line input/observation relations and observation-level morphisms (`L0`–`L3`). |
| `net.http1.inst.room`, `net.udp.inst.room` | `Silmaril.Net.Http1.Inst.room`, `Silmaril.Net.Udp.Inst.room` | [`Nodes/Net/Defs.lean`](../../../Silmaril/LogicGraph/Nodes/Net/Defs.lean) | Wire-level HTTP/1.1 and unreliable UDP packet-network rooms. |

### Adjacent parser, operational, concurrency, and data modules on `main`

| Area | Existing modules on `main` | Key existing definitions / facts | Guide |
| --- | --- | --- | --- |
| **Server core, state, SC, liveness, TCP** | [`Servers/Core/Defs.lean`](../../../Silmaril/Servers/Core/Defs.lean), [`Core/Thms.lean`](../../../Silmaril/Servers/Core/Thms.lean), [`Conn/Defs.lean`](../../../Silmaril/Servers/Conn/Defs.lean), [`Live/Defs.lean`](../../../Silmaril/Servers/Live/Defs.lean), [`State/Defs.lean`](../../../Silmaril/Servers/State/Defs.lean), [`State/Component/Defs.lean`](../../../Silmaril/Servers/State/Component/Defs.lean), [`State/SharedFs/Defs.lean`](../../../Silmaril/Servers/State/SharedFs/Defs.lean), [`Sessions/Defs.lean`](../../../Silmaril/Servers/Sessions/Defs.lean), [`Observe/Defs.lean`](../../../Silmaril/Servers/Observe/Defs.lean), [`Tcp/Defs.lean`](../../../Silmaril/Servers/Tcp/Defs.lean), [`Transport/Defs.lean`](../../../Silmaril/Servers/Transport/Defs.lean) | `Sig`, `ReqId`, `Event`, `Trace`, `Machine`, `Machine.server`, `Machine.pipeServer`, `Sen.lin`, `Sen.sc`, `Sen.inOrder`, `counterTrace`, `ITrace`/`ISen.answered`/`IRun.Fair`/`PRun.Fair`, `Atomic`, Herlihy–Wing `Linearizable`, `Abstraction`, `Transport.Parse`, `AtMost`/`AtLeast`/`Exactly`. | [http-servers.md](../http-servers.md), [http-servers-observation.md](../http-servers-observation.md), [servers-tcp.md](../servers-tcp.md) |
| **Game semantics** | [`Games/Sig/Defs.lean`](../../../Silmaril/Games/Sig/Defs.lean), [`Strategy/Defs.lean`](../../../Silmaril/Games/Strategy/Defs.lean), [`LTS/Defs.lean`](../../../Silmaril/Games/LTS/Defs.lean), [`Div/Defs.lean`](../../../Silmaril/Games/Div/Defs.lean), [`Institution/Defs.lean`](../../../Silmaril/Games/Institution/Defs.lean), [`DInstitution/Defs.lean`](../../../Silmaril/Games/DInstitution/Defs.lean) | Effect signatures `Sig`, legal plays, `Strategy E F`, `LTS` as strategies, `DStrategy` with divergence/infinite plays, `GInst`/`DGInst`. | [games.md](../games.md) |
| **Byte parsing & streaming formats** | [`Parse/ByteParse/Defs.lean`](../../../Silmaril/Parse/ByteParse/Defs.lean), [`ByteParse/Thms.lean`](../../../Silmaril/Parse/ByteParse/Thms.lean), [`Formats/JsonWire/Grammar/Thms.lean`](../../../Silmaril/Formats/JsonWire/Grammar/Thms.lean), [`Semantics/Streams/Defs.lean`](../../../Silmaril/Semantics/Streams/Defs.lean), [`Semantics/Tokens/Defs.lean`](../../../Silmaril/Semantics/Tokens/Defs.lean), [`Semantics/Acceptors/Defs.lean`](../../../Silmaril/Semantics/Acceptors/Defs.lean) | In-place `ByteArray` cursor `Parser α` with `Sound G p` and `Complete G p`; staged reader-vs-grammar proofs; chunk-stream limits, rechunking invariance, transducers, and interleaved acceptors. | [format-languages.md](../format-languages.md), [stream-languages.md](../stream-languages.md) |
| **Argv grammar as data** | [`Cli/Args/Defs.lean`](../../../Silmaril/Cli/Args/Defs.lean), [`Cli/Institution/Defs.lean`](../../../Silmaril/Cli/Institution/Defs.lean) | `Command`, `Opt`, `Pos`, `scan`, `interpret`, derived parser soundness/completeness and normal-form rendering, grammar morphisms (`Extends`). | [cli.md](../cli.md) |
| **Operational semantics, policies & fuel** | [`Semantics/Operational/Policy/Defs.lean`](../../../Silmaril/Semantics/Operational/Policy/Defs.lean), [`Program/Defs.lean`](../../../Silmaril/Semantics/Operational/Program/Defs.lean), [`Determinism/Defs.lean`](../../../Silmaril/Semantics/Operational/Determinism/Defs.lean), [`Determinism/Fuel/Defs.lean`](../../../Silmaril/Semantics/Operational/Determinism/Fuel/Defs.lean), [`Execution.lean`](../../../Silmaril/Semantics/Operational/Execution.lean), [`Projection/Defs.lean`](../../../Silmaril/Semantics/Operational/Projection/Defs.lean), [`Logic/Operational/Defs.lean`](../../../Silmaril/Logic/Operational/Defs.lean) | `OpSem`, `WithUB`, `HasOpSem`, `Outcome`, `WithUB.Included` vs `WithUB.Permits`, `HasOpSem.Refines`, `DetFrom`, `NonTrapDetAt`, `Oracle`, `StepsN`, `Enumerator`, `Projection`, `Signature.institution`. | [opsem-programs.md](../opsem-programs.md), [opsem-determinism.md](../opsem-determinism.md), [operational-finite-projection.md](../operational-finite-projection.md), [operational-institutions.md](../operational-institutions.md) |
| **Shared-state SC & finite schedules** | [`Logic/BrookesSC/Thms.lean`](../../../Silmaril/Logic/BrookesSC/Thms.lean), [`Games/BrookesSC/Thms.lean`](../../../Silmaril/Games/BrookesSC/Thms.lean), [`Machine/MulticoreVM/Defs.lean`](../../../Silmaril/Machine/MulticoreVM/Defs.lean) | Brookes shared-state SC institution (`World`, `Program`, `Target`, `Behavior.atomic`); `MulticoreVM` explicit `Schedule`-parameterized execution and quotient traces. | [brookes-sc-institution.md](../brookes-sc-institution.md), [process-shared-store-sc.md](../process-shared-store-sc.md), [multicore-vm.md](../multicore-vm.md) |
| **Temporal logic** | [`Logic/Temporal/LTL.lean`](../../../Silmaril/Logic/Temporal/LTL.lean), [`LTL/Examples.lean`](../../../Silmaril/Logic/Temporal/LTL/Examples.lean) | Infinite-trace LTL (`next`, `eventually`, `always`, `until`, `weakUntil`, `release`), NNF, institution and PL comorphism. | [logic-temporal.md](../logic-temporal.md) |
| **Kernel-friendly byte maps** | [`Data/BytesTrie/Defs.lean`](../../../Silmaril/Data/BytesTrie/Defs.lean), [`BytesTrie/Thms.lean`](../../../Silmaril/Data/BytesTrie/Thms.lean) | Canonical `BytesMap α` (`List UInt8 → Option α`), extensionality, fast kernel lookup/update on materialized maps, `Init`-only dependency. | [finmaps.md](../finmaps.md) |
| **Containers** | [`Containers/Institution/Defs.lean`](../../../Silmaril/Containers/Institution/Defs.lean), [`Containers/Machine/Defs.lean`](../../../Silmaril/Containers/Machine/Defs.lean) | `MachRuntime`, `ClonePolicy` (`seqPolicy` vs `machinePolicy`), `vpre`/`wlp`/`wp`, and existing Redis container verification plan. | [containers.md](../containers.md) |

---

## 2. Proposed bridges (not yet implemented)

Every entry below is a **Proposed bridge** specifying how the Redis formalization should connect to existing `main` infrastructure rather than duplicating it, together with the exact proof obligations each bridge requires.

### Proposed bridge 1: Redis as a `Silmaril.Servers` instance (Primary bridge)

- **Existing target:** `Silmaril.Servers.Core` (`Sig`, `Machine`, `Machine.server`, `Machine.pipeServer`, `Sen.lin`, `Sen.sc`, `Sen.inOrder`), `Silmaril.Servers.State` (`Atomic`, `Abstraction`), `Silmaril.Servers.Live` (`ITrace`, `ISen.answered`, `IRun.Fair`, `PRun.Fair`), `Silmaril.Servers.Sessions` (`CEvent`), and `Silmaril.Servers.Tcp` (`Transport.PMap`, `AtMost`/`AtLeast`/`Exactly`).
- **Proposed construction:**
  1. Instantiate `Servers.Sig` at `redisSig := ⟨Cmd, Reply⟩` (and a coarser `redisRawSig := ⟨List ByteArray, RespFrame⟩` related by a `Servers.Hom` morphism projecting RESP frames / argv to abstract commands and replies!).
  2. Read the single-command Redis relational semantics as a `Servers.Machine redisSig Store` (equivalently `Servers.State.Atomic Store Cmd Reply`).
  3. Immediately reuse `Machine.pipeServer` for pipelined single-primary Redis—inheriting linearizability (`Sen.lin`), SC (`Sen.sc`), in-order per-connection replies (`Sen.inOrder`), and fair-scheduler request-answer liveness (`Machine.PRun.answered` once `Machine.Total` is proved for the Redis handler).
  4. Build a `Servers.Tcp`-style partial reading `respReading` over `Silmaril.Servers.Transport` that parses RESP2/inline request streams and RESP2/RESP3 response streams per connection—improving on `h1Read` by keeping `incomplete` and `malformed` distinct.
- **Proof obligations:**
  - `Machine.Total` for the Redis handler (every command yields either a normal reply or a defined `-ERR`/`-WRONGTYPE` reply—never silently stuck).
  - Surjectivity of the reply projection on `Hom` morphisms if reflecting linearizability along coarser views (matching `Servers.Core` `Hom.lin_trace_iff`, which requires `h.resp` surjective).
  - Framing round-trip (`decode (encode r) = ok r []`) and rechunking monotonicity for `respReading`.
- **Region / `regions.toml` note:** `Servers` currently has `deps = ["Prelude", "Semantics", "Logic", "Cli", "Games", "Wasm", "Process"]` ([`regions.toml`](../../../regions.toml)). Note that `Servers` does **not** currently list `Formats` or `Parse` in `deps`. Where the Redis modules live (e.g., under `Servers`, `Formats` + `Servers`, or a dedicated region added in its own deliberate `regions.toml` commit per [`AGENTS.md`](../../../AGENTS.md)) will be settled by the **First Lean slice** PR.

### Proposed bridge 2: RESP wire parser via `ByteParse` / `Formats` / `Semantics.Streams`

- **Existing targets:** [`Silmaril.Parse.ByteParse`](../../../Silmaril/Parse/ByteParse/Defs.lean) (cursor `ByteArray` parser with `Sound`/`Complete`), [`Silmaril.Formats.JsonWire.Grammar`](../../../Silmaril/Formats/JsonWire/Grammar/Thms.lean) (staged byte-grammar proof pattern), and [`Silmaril.Semantics.Streams`](../../../Silmaril/Semantics/Streams/Defs.lean) / [`Tokens`](../../../Silmaril/Semantics/Tokens/Defs.lean) (chunk-stream rechunking invariance).
- **Proposed construction:**
  1. Define a declarative RESP2/RESP3 byte-framing relation `RespGrammar : List UInt8 → RespFrame → Prop` (independent of any parser).
  2. Implement a cursor decoder (either over `ByteParse` or a standalone `ByteArray` cursor avoiding `Parse`'s dependency on `Wasm` in [`regions.toml`](../../../regions.toml)—note `Parse` currently has `deps = ["Wasm"]`!) with explicit `ok`/`incomplete`/`malformed` outcomes.
  3. Prove encoder-in-grammar, decoder soundness, decoder completeness, and chunk-boundary rechunking invariance (matching `Semantics.Streams.limit_eq_of_cofinal`).
- **Caution from repo inspection:** Because `Silmaril.Parse` currently imports `Silmaril.Wasm.Binary.Basic` (`deps = ["Wasm"]` in [`regions.toml`](../../../regions.toml)), a Redis RESP parser that wants to stay lightweight (no Wasm dependency) should either live in `Formats` (or a clean `ByteArray` cursor layer) rather than importing `Silmaril.Parse.ByteParse` directly unless `ByteParse` is first factored out of `Wasm`.

### Proposed bridge 3: Redis argv grammar modeled after `Silmaril.Cli.Args`

- **Existing target:** [`Silmaril.Cli.Args`](../../../Silmaril/Cli/Args/Defs.lean) ([guide](../cli.md)).
- **Proposed construction:** Do **not** force Redis commands into POSIX `getopt`/`clap` (`-f`/`--flag`) syntax; instead, adopt `Silmaril.Cli.Args`'s **grammar-as-data** pattern for Redis keyword/subcommand grammars:
  - Declarative `RedisCmdSpec` records (command name, subcommand, arity rule, keyword flags, mutual-exclusion groups, typed argument decoders).
  - Derived parser `parseArgv : List ByteArray → Except CmdParseError Cmd`, canonical renderer `renderArgv : Cmd → List ByteArray`, round-trip law, and grammar-extension monotonicity (mirroring `Command.Extends` in `Cli.Args` so adding new Redis 7.x/8.x flags like `SET ... IFEQ` preserves old command parses).

### Proposed bridge 4: Choice-trace VM and operational refinement via `Silmaril.Semantics.Operational`

- **Existing targets:** [`Silmaril.Semantics.Operational.Policy`](../../../Silmaril/Semantics/Operational/Policy/Defs.lean), [`Program`](../../../Silmaril/Semantics/Operational/Program/Defs.lean), [`Determinism`](../../../Silmaril/Semantics/Operational/Determinism/Defs.lean), [`Determinism/Fuel`](../../../Silmaril/Semantics/Operational/Determinism/Fuel/Defs.lean), [`Projection`](../../../Silmaril/Semantics/Operational/Projection/Defs.lean), and [`Logic.Operational`](../../../Silmaril/Logic/Operational/Defs.lean).
- **Proposed construction:**
  1. Expose the Redis step relation as a `WithUB` / `HasOpSem` (distinguishing normal replies, defined Redis errors, and explicit `ub` for out-of-scope commands/profiles) and as a `Logic.Operational.Signature` model for single-step atomic edge claims.
  2. Connect the finite `BytesMap`-backed executable store to the abstract `Key → Option Entry` store via [`Operational.Projection`](../../../Silmaril/Semantics/Operational/Projection/Defs.lean) (`execution_readback`) and [`Data.BytesTrie`](../../../Silmaril/Data/BytesTrie/Thms.lean) (`BytesMap.ext_iff`, `BytesMap.exists_of_finite`).
  3. Relate the finite choice-trace VM (`runVM`) to the relational semantics by soundness and existential completeness (as specified in [semantics-and-vm.md](semantics-and-vm.md#3-finite-choice-trace-vm-soundness-and-existential-completeness)), and on the deterministic core fragment (`GET`/`SET`/`DEL`/`INCR`/`LPUSH`/`LPOP`), prove `OpSem.DetFrom` so `Oracle.may_iff_run`-style correspondence applies.

### Proposed bridge 5: Interactive sessions & client-server composition via `Silmaril.Games`

- **Existing targets:** [`Silmaril.Games.Sig`](../../../Silmaril/Games/Sig/Defs.lean), [`LTS`](../../../Silmaril/Games/LTS/Defs.lean), [`Institution`](../../../Silmaril/Games/Institution/Defs.lean) (`GInst`, `GInstRef`), [`DInstitution`](../../../Silmaril/Games/DInstitution/Defs.lean) (`DGInst`).
- **Proposed construction:**
  1. Model a single-connection Redis session (including stateful session features: `SELECT db`, `HELLO 2/3`, `MULTI`/`EXEC`/`WATCH`, blocking commands `BLPOP`, and Pub/Sub `SUBSCRIBE` push notifications!) as a game `E ↠ F` where `F` is the client-facing Redis command/reply effect signature and `E` is the lower host signature (clock/expiry ticks, random choice oracle, or backing storage/persistence calls).
  2. Compose a Redis server strategy with a host handler (`Games.Handler`) or link a client component against Redis using `Games.Composition`—turning blocking commands and Pub/Sub pushes into first-class interaction plays in `GInst` / `DGInst` (where `DGInst` can distinguish a server that silently diverges from one that blocks waiting for a peer's `LPUSH`!).
- **Why both `Servers` and `Games` are needed:** `Servers.Core` excels at multi-connection concurrency, pipelining, linearizability (`Sen.lin`), and SC (`Sen.sc`) over request/response traces; `Games` excels at compositional component linking, explicit lower host effects (clock/RNG/storage), and non-request-response push/blocking protocols (`SUBSCRIBE`, `BLPOP`).

### Proposed bridge 6: Eventual consistency & storage comparison via `Servers.Live` and `Logic.Temporal.LTL`

- **Existing targets:** [`Silmaril.Servers.Live`](../../../Silmaril/Servers/Live/Defs.lean) (`ITrace`, `ISen`, `ISen.always`, `IRun.Fair`), [`Silmaril.Logic.Temporal.LTL`](../../../Silmaril/Logic/Temporal/LTL.lean), and [`Silmaril.Servers.State.SharedFs`](../../../Silmaril/Servers/State/SharedFs/Defs.lean) (which already models an external environment mutating shared state between atomic runs!).
- **Proposed construction:**
  1. Define a common key-value / object-storage `Servers.Sig` (or two signatures linked by `Servers.Hom`: Redis KV vs S3 REST object ops) so that finite-trace safety specs (`Sen.lin`, `Sen.sc`, stale-read safety) and infinite-run convergence specs (`ISen` / LTL `eventually (always converged)`) live in the same framework.
  2. Prove trace-inclusion / separation theorems between the four profiles in [concurrency-and-storage.md](concurrency-and-storage.md#formalization-principle-decouple-api-signature-from-consistency-profile):
     - Redis single-primary linearizable traces ⊂ Scoped AWS S3 object traces (when restricted to single-key ops, because AWS S3 lacks cross-key atomicity);
     - Scoped AWS S3 object traces ⊂ Generic weaker S3-compatible object store traces (because generic stores allow stale `GET`/`LIST` prefixes);
     - Eventual convergence holds on `ITrace` only under explicit quiescence + link-fairness hypotheses.

### Proposed bridge 7: Containerized `redis-server` via `Silmaril.Containers` (Later stage)

- **Existing target:** [`docs/projects/containers.md#real-images-loading-redis`](../containers.md#real-images-loading-redis), [`Silmaril.Containers.Institution`](../../../Silmaril/Containers/Institution/Defs.lean), [`Silmaril.Containers.Machine`](../../../Silmaril/Containers/Machine/Defs.lean).
- **Proposed construction:** Reuse the existing 8-step plan in `containers.md`—linking the RESP-over-TCP `Servers.Core` specification (Step 8 of `containers.md`) to `Containers.Http`-style runtime platform readings, while preserving the honest boundary that verifying the actual `redis-server` ELF binary requires the planned parallel x86-64 machine semantics (because `bioInit` calls `pthread_create` unconditionally at startup).

### Proposed bridge 8: Logic graph registration (`Silmaril.LogicGraph`)

- **Existing target:** [`Silmaril.Project.Registry.Institution`](../../../Silmaril/Project/Registry/Institution/Defs.lean) and [`docs/projects/logic-graph.md`](../logic-graph.md).
- **Proposed construction:** Once any new Redis-specific institution, room, comorphism, or consequence system lands (if one is needed beyond instantiating `Servers.room` and `Games.GInst`), register it in the `LogicGraph` view (`Silmaril/LogicGraph/Nodes/...`), never by making library regions import `Project`.

## Reconciliation hooks

When the concurrent PRs land:
- Move implemented bridges from **Section 2 (Proposed bridges)** to a verified **Landed bridges** table with exact module paths, theorem names, and `lake build` commands.
- Record any `regions.toml` dependency changes approved in the First Lean Slice PR.
