# Repository bridges: landed integrations and open scope

This document records the **checked bridges on `main`** connecting Redis (#5848, #5861, #5894, #5910) and single-key object storage (#5847, #5902) to Silmaril's existing server, game, and relational frameworks—explicitly clarifying **room/state-history vs game observations**—and separates them from the remaining **open/planned bridges**.

---

## 1. Existing foundational infrastructure reused on `main`

The Redis and object-store developments live inside the existing `Servers` region (`Silmaril/Servers/Redis/` and `Silmaril/Servers/ObjectStore/`), reusing existing checked frameworks with **no [`regions.toml`](../../../../regions.toml) changes**:

| Existing infrastructure | Modules on `main` | Reused by Redis / ObjectStore |
| --- | --- | --- |
| **Server institution, traces & room** (`servers.room`) | [`Servers/Core/Defs.lean`](../../../../Silmaril/Servers/Core/Defs.lean), [`Core/Thms.lean`](../../../../Silmaril/Servers/Core/Thms.lean), [`Nodes/Servers/Defs.lean`](../../../../Silmaril/LogicGraph/Nodes/Servers/Defs.lean) | `Servers.Sig`, `Servers.room`, `Machine`, `Model`, `Trace`, `Trace.seq`, `Sen.lin` |
| **State servers, atomic handlers & histories** | [`Servers/State/Defs.lean`](../../../../Silmaril/Servers/State/Defs.lean), [`State/Thms.lean`](../../../../Silmaril/Servers/State/Thms.lean), [`State/Traces/Defs.lean`](../../../../Silmaril/Servers/State/Traces/Defs.lean), [`State/Traces/Thms.lean`](../../../../Silmaril/Servers/State/Traces/Thms.lean) | `State.Atomic`, `State.Atomic.ofFun`, `State.Op`, `State.Ev`, `State.Hist`, `State.Legal`, `State.Explains`, `State.RetBeforeCall`, `State.RealTime`, `State.Linearizable`, `State.Serializable`, `State.Server.closed`, `Server.Refines`, `closed_linearizable`, `closed_hists_of_linearizable` (added in #5902) |
| **Relational query denotations** | [`Semantics/Relational/Query/Defs.lean`](../../../../Silmaril/Semantics/Relational/Query/Defs.lean) | `QueryRel`, `QueryRel.ofTotal`, `QueryRel.observe` (backing `Redis.Outcomes`, `sequential`, `endings`) |
| **Game semantics & LTS strategies** (`games.g_inst`) | [`Games/Sig/Defs.lean`](../../../../Silmaril/Games/Sig/Defs.lean), [`Games/Strategy/Defs.lean`](../../../../Silmaril/Games/Strategy/Defs.lean), [`Games/LTS/Defs.lean`](../../../../Silmaril/Games/LTS/Defs.lean), [`Nodes/Games/Defs.lean`](../../../../Silmaril/LogicGraph/Nodes/Games/Defs.lean) | `Games.Sig`, `Games.Sig.empty`, `Games.Move`, `Games.LTS`, `Games.Strategy.ofLTS`, `Games.LTS.Denotes` |

Other existing frameworks remain available for future stages (see Section 3): `Servers.Conn`, `Servers.Live`, `Servers.Tcp`, `Servers.Transport`, `Games.DGInst`, `Logic.Temporal.LTL`, `Semantics.Operational.{Policy,Program,Determinism,Projection}`, `Semantics.{Streams,Tokens,Acceptors}`, `Cli.Args`, `Data.BytesTrie`, and `Containers`.

---

## 2. Landed bridges (Checked on `main`)

### Bridge 1: Redis core to `State.Atomic` and `QueryRel` (#5848)

- **Modules:** [`Silmaril/Servers/Redis/Defs.lean`](../../../../Silmaril/Servers/Redis/Defs.lean), [`Thms.lean`](../../../../Silmaril/Servers/Redis/Thms.lean), [`Kv/Defs.lean`](../../../../Silmaril/Servers/Redis/Kv/Defs.lean), [`Kv/Thms.lean`](../../../../Silmaril/Servers/Redis/Kv/Thms.lean).
- **Bridge:** `atomic : State.Atomic Store Command Reply := State.Atomic.ofFun step`; `Outcomes Input Result := QueryRel Store Input Result`; `run_legal` and `concurrent_legal` connect executable schedules to `State.Legal atomic`.
- **Self-contained wire parser (#5894):** [`Silmaril/Servers/Redis/Resp/Defs.lean`](../../../../Silmaril/Servers/Redis/Resp/Defs.lean) and [`Resp/Thms.lean`](../../../../Silmaril/Servers/Redis/Resp/Thms.lean) define the positive multibulk grammar and pure reader directly over `List UInt8` inside `Servers`, avoiding `Silmaril.Parse`'s `Wasm` dependency in [`regions.toml`](../../../../regions.toml).

### Bridge 2: Server institution & room (`Silmaril.Servers.Redis.Institution`, #5910)

- **Modules:** [`Silmaril/Servers/Redis/Institution/Defs.lean`](../../../../Silmaril/Servers/Redis/Institution/Defs.lean), [`Institution/Thms.lean`](../../../../Silmaril/Servers/Redis/Institution/Thms.lean).
- **Definitions:**
  - `signature : Servers.Sig := State.sig Command Reply`
  - `room := Servers.room signature` (instantiates the registered `servers.room` without needing a separate Redis-only institution)
  - `machine : Machine signature Store := atomic.machine`
  - `model (initial : Store) : Model signature := (State.Server.closed atomic initial).model`
  - `logTrace (log : List (State.Op Command Reply)) : Trace signature := Trace.seq (log.map fun op => (⟨op.id, 0⟩, op.req, op.resp))`
  - `History.timeline` / `History.toStateHist (history : History) (reply : Nat → Reply) : State.Hist Command Reply` — attaches `(invoked, .call id command)` and `(returned, .ret id (reply id))` and sorts them in observed event order.

**Checked theorems ([`Silmaril/Servers/Redis/Institution/Thms.lean`](../../../../Silmaril/Servers/Redis/Institution/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `machine_run_iff` | `machine.Run initial (State.opsHistory log) final ↔ run initial (log.map fun o => (o.id, o.req)) = (log, final)` |
| `model_logTrace_iff` | `(log.map State.Op.id).Nodup → ((model initial).Tr (logTrace log) ↔ ∃ final, run initial (log.map fun o => (o.id, o.req)) = (log, final))` |
| `retBeforeCall_iff` | `history.Valid → (State.RetBeforeCall (history.toStateHist reply) first second ↔ ∃ a ∈ history, ∃ b ∈ history, a.id = first ∧ b.id = second ∧ a.returned < b.invoked)` |
| `concurrent_state_linearizable` | `concurrent initial history outcome → MatchesReplies reply outcome.1 → State.Linearizable atomic initial (history.toStateHist reply)` |
| `sc_state_serializable` | `SequentiallyConsistent initial history reply → State.Serializable atomic initial (history.toStateHist reply)` |
| `state_linearizable_without_client_order` | `∃ history reply, State.Linearizable atomic Store.empty (history.toStateHist reply) ∧ ¬ SequentiallyConsistent Store.empty history reply` |
| `room_sat_lin` | `room.Sat (model initial) (Sen.lin (machine.Hist initial))` |

#### Clarifying room / state-history observations

Four subtle observation boundaries govern this bridge:

1. **IDs in `machine` vs `run`:** `machine.Run` operates on `State.opsHistory log` (command/reply pairs without occurrence IDs), whereas `run` preserves occurrence IDs (`machine_run_iff`). `model_logTrace_iff` requires `(log.map State.Op.id).Nodup` so each occurrence maps to a distinct connection ID `⟨op.id, 0⟩`.
2. **Closed host scope:** `model initial` is the closed atomic server host (`State.Server.closed atomic initial`) with no external environment writes; it includes pending calls and arbitrary scheduling of arrived requests, and satisfies the room's linearizability sentence (`room_sat_lin`).
3. **Real-time edges preserved, client identities dropped:** `History.toStateHist` preserves occurrence IDs, replies, and every real-time `State.RetBeforeCall` edge (`retBeforeCall_iff`), **but drops Redis client IDs**. Because `State.toTrace` assigns one connection per occurrence (`⟨id, 0⟩`, `State.OnePerConn`), the core institution's `Sen.sc` (which preserves event order per connection) cannot enforce multi-call program order within a Redis client. Instead, Redis enforces per-client program order directly via `SCOrder`, and `sc_state_serializable` projects `SequentiallyConsistent` only to `State.Serializable`.
4. **Checked separation (`state_linearizable_without_client_order`):** In [`Silmaril/Proofs/Servers/Redis/Institution.lean`](../../../../Silmaril/Proofs/Servers/Redis/Institution.lean), a single client pipelines two overlapping calls on `Store.empty`:
   - `pipelinedSet := ⟨id := 0, client := 0, command := .set [] [1], invoked := 0, returned := 2⟩`
   - `pipelinedGet := ⟨id := 1, client := 0, command := .get [], invoked := 1, returned := 3⟩`
   - Recorded replies: `0 ↦ .ok`, `1 ↦ .null`.
   Because `[0, 2]` and `[1, 3]` overlap in real time and `History.toStateHist` has no client ID, `State.Linearizable` accepts the reversed explanation `[pipelinedGet, pipelinedSet]` (returning `[.null, .ok]`). By contrast, Redis's `SequentiallyConsistent` (via `sc_iff_run_of_one_client`) enforces client `0`'s invocation order `0 < 1`, forcing `[pipelinedSet, pipelinedGet]` (returning `[.ok, .bulk [1]]`) and rejecting `pipelinedReply`.

### Bridge 3: Serial game semantics (`Silmaril.Servers.Redis.Game`, #5910)

- **Modules:** [`Silmaril/Servers/Redis/Game/Defs.lean`](../../../../Silmaril/Servers/Redis/Game/Defs.lean), [`Game/Thms.lean`](../../../../Silmaril/Servers/Redis/Game/Thms.lean).
- **Definitions:**
  - `questions : Games.Sig := ⟨Nat × Command, fun _ => Reply⟩` — opponent chooses `(id, command)`; server answers with `Reply`.
  - `Move := Games.Move Games.Sig.empty questions` — no lower host effect interface (`Games.Sig.empty`).
  - `Config`: `ready (store : Store) | pending (store : Store) (request : Nat × Command)`.
  - `Transition`: `.ask` transitions `.ready store → .pending store request` on `some (.inr (.ask request))`; `.answer` commits `step store request.2` and transitions `.pending store request → .ready (step store request.2).2` on `some (.inr (.ans request (step store request.2).1))`.
  - `lts initial : Games.LTS Games.Sig.empty questions := ⟨Config, .ready initial, Transition⟩`.
  - `strategy initial : Games.Strategy Games.Sig.empty questions := Games.Strategy.ofLTS (lts initial)`.
  - `logPlay log` encodes each `State.Op` as `[.inr (.ask (o.id, o.req)), .inr (.ans (o.id, o.req) o.resp)]`.
  - `Game.toTrace play : Trace signature` maps `.inr (.ask (id, command)) ↦ .recv ⟨id, 0⟩ command` and `.inr (.ans (id, _) reply) ↦ .send ⟨id, 0⟩ reply`.

**Checked theorems ([`Silmaril/Servers/Redis/Game/Thms.lean`](../../../../Silmaril/Servers/Redis/Game/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `Game.lts_denotes_strategy` | `(lts initial).Denotes (strategy initial)` |
| `Game.completed_run_iff` | `(lts initial).Run (.ready initial) play (.ready final) ↔ ∃ schedule, play = logPlay (run initial schedule).1 ∧ (run initial schedule).2 = final` |
| `Game.toTrace_logPlay` | `toTrace (logPlay log) = logTrace log` |
| `Game.run_play_model` | `(schedule.map Prod.fst).Nodup → (model initial).Tr (toTrace (logPlay (run initial schedule).1))` |
| `Game.concurrent_play` | `concurrent initial history outcome → (lts initial).Run (.ready initial) (logPlay outcome.1) (.ready outcome.2) ∧ (model initial).Tr (toTrace (logPlay outcome.1))` |

#### Clarifying game observations vs state-history observations

| Aspect | `History.toStateHist` (`Institution`) | `Game.strategy` / `Game.logPlay` (`Game`) |
| --- | --- | --- |
| **Order observed** | **External call/return event order** (calls may overlap in real time) | **Chosen serial server execution order** (strictly alternating `ask`/`answer`, idle-to-idle `.ready → .pending → .ready`) |
| **Occurrence ID uniqueness** | Required upfront by `history.Valid` | **Free opponent inputs** in `lts`/`strategy`; freshness (`Nodup`) is imposed only when projecting into `model initial` (`run_play_model`, `concurrent_play`) |
| **Client identities** | Dropped (`State.toTrace` uses one connection `⟨id, 0⟩` per occurrence) | Not represented (each play is a serialized execution schedule) |
| **Lower host effects** | None (closed atomic host) | None (`Games.Sig.empty`) |
| **Relation between the two** | `concurrent_state_linearizable` explains the overlapping call/return history via `outcome.1` | `concurrent_play` produces the completed game play `logPlay outcome.1` and projects it via `toTrace_logPlay` to `logTrace outcome.1` in `model initial` |

### Bridge 4: Single-key object storage and fixed-key Redis bridge (#5847, #5902)

- **Modules:** [`Silmaril/Servers/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/ObjectStore/Defs.lean), [`ObjectStore/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Thms.lean), [`ObjectStore/Progress/Defs.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Defs.lean), [`Progress/Thms.lean`](../../../../Silmaril/Servers/ObjectStore/Progress/Thms.lean), [`Silmaril/Servers/Redis/ObjectStore/Defs.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Defs.lean), [`ObjectStore/Thms.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Thms.lean), [`ObjectStore/Checks.lean`](../../../../Silmaril/Servers/Redis/ObjectStore/Checks.lean), plus `State.closed_hists_of_linearizable` in [`Silmaril/Servers/State/Traces/Thms.lean`](../../../../Silmaril/Servers/State/Traces/Thms.lean).
- **Bridge:** Reuses `State.Hist`, `State.Server.closed`, `Server.Refines`, `closed_linearizable`, and `closed_hists_of_linearizable` to transfer completed fixed-key Redis executions (`GET`, plain `SET`, singleton `DEL`) from `Redis.Store.empty` into `ObjectStore.strong Bytes` (`strong_of_concurrent`) and `ObjectStore.replicated Bytes others` (`replicated_of_concurrent`), while excluding `staleEvents` (`stale_not_observed`). See [concurrency-and-storage.md](concurrency-and-storage.md#3-fixed-key-redis-to-object-bridge-silmarilserversredisobjectstore-5902) for exact scope and theorems.

### Bridge 5: Scheduling-trace VM replay (`Silmaril.Servers.Redis.Trace`, #5861)

- **Modules:** [`Silmaril/Servers/Redis/Trace/Defs.lean`](../../../../Silmaril/Servers/Redis/Trace/Defs.lean), [`Trace/Thms.lean`](../../../../Silmaril/Servers/Redis/Trace/Thms.lean), [`Silmaril/Proofs/Servers/Redis/Trace.lean`](../../../../Silmaril/Proofs/Servers/Redis/Trace.lean), [`tools/redis-trace/Demo.lean`](../../../../tools/redis-trace/Demo.lean).
- **Bridge:** Connects executable choice-index decoding (`Trace.schedule?`, `Trace.run`) directly to `Redis.concurrent` via `Trace.run_sound`, `Trace.run_choice_count`, and `Trace.run_complete`, over arbitrary `Store`, finite completed `History`, and full `Observation`. See [semantics-and-vm.md](semantics-and-vm.md#4-scheduling-trace-vm-checked-on-main-5861) for exact signatures, scoped completeness boundaries, and reproducible demo output.

*(Note: Separate standalone C1 slices **#5919** [`Session/Thms.lean`](../../../../Silmaril/Servers/Redis/Session/Thms.lean), **#5936** [`Transaction/Thms.lean`](../../../../Silmaril/Servers/Redis/Transaction/Thms.lean), and **#5946** [`Lifetime/Thms.lean`](../../../../Silmaril/Servers/Redis/Lifetime/Thms.lean) have also landed on `main`; except for `Transaction.run_blockAtomic` targeting `Blocks.blockAtomic`, they are not yet integrated into `Resp`, `Trace`, `Institution`, `Game`, or `ObjectStore`.)*

---

## 3. Remaining open / planned bridges (Not on `main`)

The following bridges from the original C4 design (#5856) remain **open scope** (not yet on `main`):

1. **Multi-connection pipelining & TCP RESP transport (`Servers.Core.Machine.pipeServer`, `Servers.Tcp`, `Semantics.Streams`):** Connecting per-connection client identity directly to `Servers.Core` connections (avoiding the one-connection-per-occurrence collapse of `State.toTrace`), plus streaming RESP2/RESP3/inline framing and response wire encoding over TCP.
2. **Interactive lower-effect & divergence-observing games (`Games.GInst` with `E ≠ Games.Sig.empty`, `Games.DGInst`):** Modeling clock/expiry ticks, random choice oracles (`SPOP`/`RANDOMKEY`), blocking commands (`BLPOP`), and Pub/Sub push frames (`SUBSCRIBE`/`PUBLISH`).
3. **Operational policy/projection & concrete finite store (`Semantics.Operational.{Policy,Projection}`, `Data.BytesTrie`):** Separating unmodeled commands via `WithUB`, and projecting an executable `BytesMap`-backed store to `Key → Option Value`.
4. **`Servers.Live` & `Logic.Temporal.LTL` liveness bridge:** `ObjectStore.Progress` currently proves conditional convergence directly over `ReplicaRun` (`State.Conf`/`State.Step`); connecting to `Servers.Live` (`ITrace`, `ISen.answered`, `IRun.Fair`) and modeling Redis asynchronous replication (`REPLICAOF`, `WAIT`, failover write loss) remain planned.
5. **Containerized `redis-server` ELF/process boundary (`Silmaril.Containers`):** Unchanged from [docs/projects/systems/containers.md#real-images-loading-redis](../../systems/containers.md#real-images-loading-redis); verifying the real binary requires parallel x86-64 semantics because `bioInit` calls `pthread_create` unconditionally at startup.
6. **Logic graph registration (`Silmaril.LogicGraph`):** No new Redis-specific institution registration was needed for #5910 because `Redis.room` and `Redis.Game.strategy` instantiate the already-registered `servers.room` and `games.g_inst`. Future Redis-specific comorphisms or institutions would register in `Silmaril/LogicGraph/Nodes/`.
