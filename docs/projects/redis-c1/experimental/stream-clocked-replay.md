# Clocked replay for generated `XADD` (standalone, wire, typed clean `EXEC`, wire clean `EXEC`, mixed standalone, and typed mixed clean `EXEC`)

> **Landing status (merged on `main`):**
> - **Semantic-only standalone clocked replay:**
>   [PR #7932](https://github.com/hiloopai/silmaril-lean/pull/7932)
>   (main merge commit [`79b449c6449684d5c9713b4b73f28e871daecce7`](https://github.com/hiloopai/silmaril-lean/commit/79b449c6449684d5c9713b4b73f28e871daecce7),
>   PR head `8922eb6019a121337ae18aa92bb222c660480bc7`).
> - **Standalone generated-`XADD` clocked wire profile (`wire-profile`):**
>   [PR #8008](https://github.com/hiloopai/silmaril-lean/pull/8008)
>   (main merge commit [`4f0717e5d1259afcf1c8b726eb7ab0eff02fa123`](https://github.com/hiloopai/silmaril-lean/commit/4f0717e5d1259afcf1c8b726eb7ab0eff02fa123),
>   PR head `0837dc1a422d7ab3f87cc965e2f24b0b7906bb48`).
> - **Typed clean-`EXEC` shared-snapshot replay (`typed-exec-replay`):**
>   [PR #8044](https://github.com/hiloopai/silmaril-lean/pull/8044)
>   (main merge commit [`3065e70a3b3a5c5e1282f7f6070121d142251974`](https://github.com/hiloopai/silmaril-lean/commit/3065e70a3b3a5c5e1282f7f6070121d142251974),
>   PR head `dc547f78f79139464ed2cfd10c7fa44ad188d4a6`).
> - **Wire clean-`EXEC` generated-`XADD` replay (`wire-exec-replay`):**
>   [PR #8982](https://github.com/hiloopai/silmaril-lean/pull/8982)
>   (main merge commit [`20e5046803468133dfa875379224924e3d7cf151`](https://github.com/hiloopai/silmaril-lean/commit/20e5046803468133dfa875379224924e3d7cf151),
>   PR head `8ef4e46fd2fc67cb8e68acc3d11d6ba0b92a4f72`).
> - **Mixed standalone wire replay (`mixed-standalone-replay`):**
>   [PR #9039](https://github.com/hiloopai/silmaril-lean/pull/9039)
>   (main merge commit [`af6b3df64a99fe3ff6aa8f42a955ea0af69ae5aa`](https://github.com/hiloopai/silmaril-lean/commit/af6b3df64a99fe3ff6aa8f42a955ea0af69ae5aa),
>   PR head `64712c33d0c4c9774698c0a7f68f9be1646866f9`).
> - **Typed mixed clean-`EXEC` batch (`mixed-exec-batch`):**
>   [PR #9710](https://github.com/hiloopai/silmaril-lean/pull/9710)
>   (main merge commit [`731859fe742658ab16dba2f983802c61c532e660`](https://github.com/hiloopai/silmaril-lean/commit/731859fe742658ab16dba2f983802c61c532e660),
>   PR head `fb5c4bb8c983a66d37d3d660de29183e1988481a`).
>
> None of these tranches claims a full Redis command parser, full command
> coverage, full client scheduling or concurrent interleaving, general wire
> transaction (`MULTI`/`EXEC`) admission or dispatch beyond the narrow
> generated-`XADD`-only clean prefix in PR #8982 (PR #9039 has no transactions
> at all, and PR #9710 is typed-only with no wire `MULTI`/`EXEC` envelope
> parser), dirty queues, `WATCH`, `DISCARD`, wire reply envelope encoding
> (`+OK`/`+QUEUED`/`*N\r\n`), key-expiry integration, raw Redis time-trace
> extraction, completeness across choice-bearing hash/set operations in the
> mixed standalone runner, nondeterministic slots in typed mixed `EXEC`, or
> bare-`*` admission in the broader `StreamArgv` / `WireHistory.Streams` /
> `WireExec.Streams` profiles.

This experimental profile extends the typed generated stream ID model
([PR #6791](https://github.com/hiloopai/silmaril-lean/pull/6791),
[stream-generated-ids.toml](stream-generated-ids.toml)) with an explicit
clocked-replay layer for standalone `XADD key [NOMKSTREAM] * field value ...`,
interleaved `<ms>-*` / explicit-ID stream commands, a standalone generated-`XADD`
wire profile, typed clean-`EXEC` shared-snapshot batches, a narrow wire
clean-`EXEC` prefix replay profile for generated-`XADD`-only transactions, a
mixed standalone wire replay profile combining clocked generated `XADD` with
clock-free `WireHistory` commands (lists, hashes, sets) on a shared
`Data.Store`, and a typed nonempty mixed clean-`EXEC` FIFO batch layer over
clocked generated `XADD` and nonblocking list slots sharing one supplied
snapshot, against pinned Redis OSS **8.12.0 GA**
(`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`,
[reference.json](../reference.json)).

[Evidence TOML (semantic)](stream-clocked-replay.toml) ·
[Definitions (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Defs.lean) ·
[Theorems (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Thms.lean) ·
[Proofs (semantic)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Basic.lean) ·
[Kernel checks (semantic)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Checks.lean) ·
[Evidence TOML (wire)](stream-clocked-wire.toml) ·
[Definitions (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Defs.lean) ·
[Theorems (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean) ·
[Proofs (wire)](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean) ·
[Kernel checks (wire)](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Checks.lean) ·
[Wire axiom audit](../../../../tests/servers/redis-data/ClockedGeneratedWireAxioms.lean) ·
[Wire runtime probe](../../../../tests/servers/redis-data/probe_stream_clocked_wire.py) ·
[Evidence TOML (typed EXEC)](stream-clocked-exec.toml) ·
[Definitions (typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Defs.lean) ·
[Theorems (typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Thms.lean) ·
[Proofs (typed EXEC)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Basic.lean) ·
[Kernel checks (typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Checks.lean) ·
[Typed EXEC axiom audit](../../../../tests/servers/redis-data/ClockedExecAxioms.lean) ·
[Typed EXEC runtime probe](../../../../tests/servers/redis-data/probe_stream_clocked_exec.py) ·
[Evidence TOML (wire EXEC)](stream-clocked-exec-wire.toml) ·
[Definitions (wire EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Defs.lean) ·
[Theorems (wire EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Thms.lean) ·
[Proofs (wire EXEC)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Basic.lean) ·
[Witnesses (wire EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Checks.lean) ·
[Wire EXEC axiom audit](../../../../tests/servers/redis-data/WireClockedExecGeneratedAxioms.lean) ·
[Wire EXEC runtime probe](../../../../tests/servers/redis-data/probe_stream_clocked_exec_wire.py) ·
[Evidence TOML (mixed standalone)](stream-clocked-replay-mixed.toml) ·
[Definitions (mixed standalone)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Defs.lean) ·
[Theorems (mixed standalone)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Thms.lean) ·
[Proofs (mixed standalone)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Basic.lean) ·
[Kernel checks (mixed standalone)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Checks.lean) ·
[Mixed standalone axiom audit](../../../../tests/servers/redis-data/WireClockedReplayMixedAxioms.lean) ·
[Evidence TOML (mixed typed EXEC)](mixed-exec-batch.toml) ·
[Definitions (mixed typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Defs.lean) ·
[Theorems (mixed typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Thms.lean) ·
[Proofs (mixed typed EXEC)](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Basic.lean) ·
[Kernel checks (mixed typed EXEC)](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Checks.lean) ·
[Mixed typed EXEC axiom audit](../../../../tests/servers/redis-data/MixedExecBatchAxioms.lean) ·
[Typed EXEC profile](typed-exec.md) ·
[Generated-ID profile](stream-generated-ids.toml) ·
[Wire stream profile](wire-streams.md)

## Execution-order typed snapshot traces

All definitions live in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Defs.lean)).

- **Typed snapshot trace (`SnapshotTrace`):**
  `abbrev SnapshotTrace := List (UInt64 × Generated.Command)` pairs each typed
  generated-stream command with an explicit command-time snapshot `now : UInt64`
  representing Redis's `commandTimeSnapshot()` when the handler runs. Pairing is
  structural—entry `i` supplies both the timestamp and the command for step `i`,
  eliminating length-mismatch side conditions.
- **Externally supplied execution order:**
  `SnapshotTrace.schedule` assigns structural occurrence identifiers `0, 1, …`
  (`schedule_snd : trace.schedule.map Prod.snd = trace`). The model replays a
  fixed trace in the supplied execution order; it does **not** schedule
  concurrent clients or lift deterministic trace replay to linearizability or
  reordered schedules.
- **Executable runner:**
  `replayTrace store trace` runs `Generated.run store trace.schedule`
  (`= Redis.runSchedule Generated.timedStep store trace.schedule`), and
  `replayResponses store trace` projects `(replayTrace store trace).1.map State.Op.resp`.

## Fixed-trace relational/runner equivalence

`TraceResult` gives the relational specification for a fixed `SnapshotTrace`:

```lean
def TraceResult (store₀ : Store) (trace : SnapshotTrace)
    (ops : List (State.Op (UInt64 × Generated.Command) Response))
    (store₁ : Store) : Prop :=
  State.Legal (State.Atomic.ofFun Generated.timedStep) store₀ ops store₁ ∧
  ops.map State.Op.req = trace
```

- `replayTrace_sound` proves that the executable runner `replayTrace` always
  satisfies `TraceResult`.
- `replayTrace_iff` proves exact equivalence for any fixed trace: there exists a
  legal operation list `ops` satisfying `TraceResult store₀ trace ops store₁`
  with responses `resps` **if and only if**
  `replayResponses store₀ trace = resps ∧ (replayTrace store₀ trace).2 = store₁`.
  Because `Generated.timedStep` is a total deterministic function, fixing the
  execution-order trace uniquely determines both responses and final store.

## Bare-`*` compensation and `UInt64` abstraction vs. Redis signed time

### Derivation and backward-clock compensation

For standalone bare-`*` `XADD`:

- `autoID (now : UInt64) (last : ID) : ID := if last.ms < now then ⟨now, 0⟩ else ID.succ last`
  matches `Generated.candidate now last .auto = some (autoID now last)`
  (`autoID_eq_candidate`), and `autoStep` specializes `Generated.step` to `.auto`
  (`autoStep_eq`).
- `clockContributes (now : UInt64) (last : ID) : Prop := last.ms < now` is
  decidable:
  - **Fresh clock (`last.ms < now`):** `autoID_clock` produces `⟨now, 0⟩`.
  - **Compensation (`now ≤ last.ms`):** `autoID_succ` produces `ID.succ last`,
    incrementing `last.seq` and carrying a saturated sequence
    `(ms, ID.maxComponent)` to `(ms + 1, 0)`.
- **Unconstrained input clock, advancing output IDs:** Input timestamps need not
  be monotonic—unchanged or regressed clocks are ordinary inputs handled by the
  successor rule. Output stream IDs strictly advance whenever `last ≠ ID.max`
  (`autoID_advance`) and are never `0-0` (`autoID_nonzero`). When neither
  snapshot contributes (`¬clockContributes now₁ (lastGenerated store key)` and
  `¬clockContributes now₂ (lastGenerated store key)`),
  `auto_time_insensitive_behind` proves `autoStep` produces the identical
  response and store for both `now₁` and `now₂`.

### `UInt64` overapproximation of signed `mstime_t`

In pinned Redis 8.12.0, `mstime_t` is `typedef long long mstime_t` (signed
64-bit; [`src/server.h` line 47][server-h-mstime]), where `-1` serves as a
no-expiry sentinel. The stream ID path casts `commandTimeSnapshot()`
(`mstime_t`) to `uint64_t` for the milliseconds component of a stream ID
([`src/t_stream.c` lines 349–358][t-stream-nextid]). The Lean model's `UInt64`
is therefore an **abstract overapproximation** of Redis's non-negative
`mstime_t` range: it covers every non-negative millisecond value Redis produces
for stream IDs, while also admitting unsigned values above `INT64_MAX` that a
signed `mstime_t` cannot hold. This overapproximation is documented rather than
refined because signed sentinel values never reach the stream ID path.

## Time erasure for explicit and `<ms>-*` commands

`isClockInsensitive : Generated.Command → Bool` is `true` for
`.xadd _ (.milliseconds _) _ _ _` (`<ms>-*`) and `.explicit _` (all explicit-ID
stream commands), and `false` for `.xadd _ .auto _ _ _` (bare-`*`).
`eraseTime tc := (0, tc.2)` replaces the timestamp with `0`.

- `milliseconds_time_projection` lifts `Generated.step_milliseconds_time_independent`,
  showing `<ms>-*` yields identical `Generated.step` results at any two
  timestamps `now₁`, `now₂`.
- `clockInsensitive_step` proves per-step time erasure: when
  `isClockInsensitive tc.2 = true`,
  `Generated.timedStep store tc = Generated.timedStep store (eraseTime tc)`.
- `clockInsensitive_trace` lifts per-step erasure to full traces by induction:
  when every command in `trace` satisfies `isClockInsensitive tc.2 = true`,
  erasing all timestamps via `trace.map eraseTime` preserves both
  `replayResponses` and the final store `(replayTrace store _).2`.

## Distinction from the model's expiry clock (model-level only)

The repository's key-expiry models ([Stage B1 `Data.ClockedStore`](clocked-store.md),
[Stage B2 `WireHistory.Clocked` / `WireExec.Clocked`](clocked-replay.md), and
[Stage B3 `ClockedSession`](clocked-session.md)) use `Lifetime.Millis` with a
**nondecreasing** advance constraint (`db.now.val ≤ now.val`) governing key
visibility and deadlines. By contrast, `ClockedReplay` takes an **unconstrained**
per-step `now : UInt64` that affects only stream ID derivation, not key
visibility or expiry deadlines.

This is strictly a **model-level separation**, **not** a claim about distinct
runtime clock samples or distinct clock hardware in Redis. In Redis 8.12.0, both
stream ID derivation (`streamNextID`) and lazy key expiry read
`server.cmd_time_snapshot` via `commandTimeSnapshot()`—the same cached value set
once per outer command execution by `enterExecutionUnit`. The Lean models keep
them separate because the expiry path enforces nondecreasing advances while the
stream ID path does not, and their modeled effects are independent.

## Evidence classes (strictly separated)

### 1. Lean proofs and kernel-checked witnesses

All 13 public theorems in
[`ClockedReplay/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Thms.lean)
(proved in
[`ClockedReplay/Basic.lean`](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Basic.lean))
use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry` and no `native_decide`:

- **Auto-ID derivation and compensation:**
  `autoID_eq_candidate`, `autoID_advance`, `autoID_nonzero`, `autoID_clock`,
  `autoID_succ`, `autoStep_eq`, `auto_time_insensitive_behind`.
- **Milliseconds projection and time erasure:**
  `milliseconds_time_projection`, `clockInsensitive_step`,
  `clockInsensitive_trace`.
- **Fixed-trace schedule and relational/runner equivalence:**
  `schedule_snd`, `replayTrace_sound`, `replayTrace_iff`.

Separately from those universal theorems,
[`ClockedReplay/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Checks.lean)
kernel-checks concrete `rfl` / `decide` witnesses for clock sensitivity,
backward-clock compensation, maxed-sequence carry, `clockContributes`
decidability, `autoStep` evaluation, behind-clock time insensitivity, `<ms>-*`
projection, multi-step trace replay with clock regression, `replayTrace_sound`,
and per-step/trace-level time erasure.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Checks
```

### 2. Finite runtime probes (independent of Lean)

Empirical runtime checks reuse the existing generated-ID probe from PR #6791:
[`tests/servers/redis-data/probe_stream_generated_ids.py`](../../../../tests/servers/redis-data/probe_stream_generated_ids.py)
against the pinned Redis 8.12.0 Docker image
`docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`
(recorded under `[runtime_probes]` in [stream-clocked-replay.toml](stream-clocked-replay.toml)).

- Covers five finite scenarios: `missing`, `wrong_type`, `clock`,
  `milliseconds`, and `exhausted`.
- **No wall-clock control:** Compensation (`clock` scenario) and exhaustion
  (`exhausted` scenario) are exercised deterministically by seeding far-future
  explicit IDs so `now ≤ last.ms` triggers the successor rule without
  manipulating the host clock.
- **Bounded real-clock observation:** The only real-clock check is
  `missing/mauto`, which brackets bare-`*` with `TIME` readings and asserts
  `lo ≤ ms ≤ hi` and `seq = 0`.
- These probes are independent finite checks against Redis
  (`compares_lean_output = false` in [stream-generated-ids.toml](stream-generated-ids.toml))
  and do not prove C refinement.

```sh
cd tests/servers/redis-data && python3 -B probe_stream_generated_ids.py
```

### 3. `EXEC` time-sharing source audit (recorded in PR #7932; modeled in PR #8044)

PR #7932 recorded the `EXEC` snapshot-sharing mechanism in pinned Redis 8.12.0
(`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`) as a **source-audit seam only**
(`[exec_time_sharing].implemented = false` in
[stream-clocked-replay.toml](stream-clocked-replay.toml)); PR #8044 subsequently
modeled this shared-snapshot mechanism for typed clean-`EXEC` batches (see
[Typed clean-`EXEC` shared-snapshot replay (PR #8044)](#typed-clean-exec-shared-snapshot-replay-pr-8044)
below):

- `commandTimeSnapshot()` ([`src/server.c` lines 263–277][server-c-snap])
  returns `server.cmd_time_snapshot`.
- `enterExecutionUnit` ([`src/server.c` lines 1450–1462][server-c-enter])
  guards taking a new snapshot on `server.execution_nesting` transitioning
  `0 → 1`.
- `call()` ([`src/server.c` lines 4222–4290][server-c-call]) calls
  `enterExecutionUnit(1, call_timer)` at ~line 4285 before invoking the handler.
- Inside `execCommand` ([`src/multi.c` lines 127–257][multi-c-exec]), the outer
  `call()` transitions nesting `0 → 1` (capturing one snapshot), whereas each
  inner `call(c, CMD_CALL_FULL)` for queued commands transitions `1 → 2`
  (skipping the snapshot), so all queued commands share one
  `commandTimeSnapshot()`.
- `streamNextID` ([`src/t_stream.c` lines 349–358][t-stream-nextid]) reads
  `commandTimeSnapshot()` for bare-`*` ID derivation.

## Standalone generated-`XADD` wire profile (PR #8008)

[PR #8008](https://github.com/hiloopai/silmaril-lean/pull/8008)
([`4f0717e5d1259afcf1c8b726eb7ab0eff02fa123`](https://github.com/hiloopai/silmaril-lean/commit/4f0717e5d1259afcf1c8b726eb7ab0eff02fa123),
[stream-clocked-wire.toml](stream-clocked-wire.toml)) adds an independently
named wire layer in namespace
`Silmaril.Servers.Redis.StreamArgv.ClockedGenerated`
([Defs.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean))
that connects framed wire bytes to `ClockedReplay.replayTrace`.

### Generated-`XADD`-only grammar and both byte encodings

- **Admitted forms (`Spec`, `decodeArgs`, `decode`):** only
  `XADD key [NOMKSTREAM] (* | <ms>-*) field value [field value ...]`:
  - `XADD` is matched case-insensitively (`foldName`).
  - `NOMKSTREAM` is an optional case-insensitive prefix (`Keyword`) immediately
    before the ID token.
  - `idSpec?` admits only bare `*` (`auto?`, `[0x2a]`) and canonical `<ms>-*`
    (`StreamArgv.Generated.milliseconds?`, where `<ms>` is a canonical unsigned
    64-bit decimal with no leading zeros except `0` and value `< 2^64`).
  - Entry payloads reuse `StreamArgv.Generated.readEntry`: at least one
    `field value` pair, an even number of trailing arguments, and
    `payloadSize ≤ maxEntryBytes`.
  - Non-`XADD` commands, explicit IDs, trim options, and other option orders
    are **unclaimed** (`decode` returns `none`). Claimed-but-malformed forms
    (e.g., missing/odd field-value pairs or oversized payload) return
    `some (.error e)`.
- **Both wire encodings and suffix preservation on rejected arguments:**
  `decodeFrame` composes `Wire.readFrame` (admitting both RESP2 multibulk
  arrays and inline command lines) with `decode`. For any syntactically valid
  wire frame, `decodeFrame bytes` returns `.ok (decode argv, rest)` with `rest`
  equal to the exact bytes following the consumed frame. In particular, when a
  frame is claimed by this profile but its arguments are rejected
  (`.ok (some (.error e), rest)`), the following bytes in `rest` are preserved
  intact for both RESP2 and inline encodings.

### Serial prefix replay with one explicit time per execution

- **One explicit timestamp per execution:**
  `wireReplay store bytes timestamps` calls
  `decodeLog bytes timestamps.length`, pairs decoded command `i` with
  `timestamps[i]` in predefined serial order (`timestamps.zip commands`), and
  runs `ClockedReplay.replayTrace store trace`, returning
  `some (responses, finalStore, suffix)`.
- **No silent truncation:** `decodeLog_length` proves that any successful
  `decodeLog bytes n = some (cmds, suffix)` yields `cmds.length = n`, so
  `timestamps.zip commands` always pairs every supplied timestamp with a
  decoded command.
- **Excess timestamps fail on a too-short log:** if `bytes` does not begin with
  `timestamps.length` consecutive valid claimed `XADD` frames (too few frames,
  framing error, unclaimed command, or argument error), `decodeLog` and
  `wireReplay` return `none`.
- **Fewer timestamps leave the exact suffix (prefix semantics):** if `bytes`
  contains more frames than `timestamps.length`, `wireReplay` consumes only the
  first `timestamps.length` frames and returns the exact unprocessed remaining
  bytes as `suffix`.

### Wire profile evidence classes (strictly separated)

1. **Universal relational and algebraic Lean theorems**
   ([Thms.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Thms.lean),
   proved in
   [Proofs/ClockedGenerated.lean](../../../../Silmaril/Proofs/Servers/Redis/StreamArgv/ClockedGenerated.lean),
   audited by
   [ClockedGeneratedWireAxioms.lean](../../../../tests/servers/redis-data/ClockedGeneratedWireAxioms.lean)):
   - `decode_iff` and `decode_full_iff` establish exact equivalence between
     `decodeArgs`/`decode` and `Spec`.
   - `decodeLog_iff` proves `decodeLog bytes n = some (cmds, suffix) ↔ DecodeLogSpec bytes n cmds suffix`,
     where `DecodeLogSpec` is the inductive relational specification over
     `Wire.Frame` and `decode`.
   - `decodeLog_length` proves `cmds.length = n`.
   - `wireReplay_iff` equates `wireReplay` to `decodeLog` composed with
     `ClockedReplay.replayResponses` and `ClockedReplay.replayTrace`.
   - `wireReplay_spec` gives the end-to-end relational theorem:
     `wireReplay store bytes timestamps = some (responses, store', suffix)`
     **if and only if** there exist `cmds` and `ops` such that
     `DecodeLogSpec bytes timestamps.length cmds suffix`,
     `ClockedReplay.TraceResult store (timestamps.zip cmds) ops store'`, and
     `ops.map State.Op.resp = responses`.
2. **Concrete kernel-checked Lean witnesses**
   ([Checks.lean](../../../../Silmaril/Servers/Redis/StreamArgv/ClockedGenerated/Checks.lean)):
   finite `rfl` / `decide` / `cbv` examples—separate from the universal
   theorems above—covering `idSpec?` parsing, `decodeArgs`/`decode` agreement,
   RESP2 and inline `Wire.readFrame`, clock-sensitive bare-`*` replies,
   behind-retained compensation, `NOMKSTREAM` missing/existing behavior, a
   serial order cut mismatch boundary (`[(5, cmd), (10, cmd)]` producing
   `[5-0, 10-0]` vs. `[(10, cmd), (5, cmd)]` producing `[10-0, 10-1]`),
   `<ms>-*` clock erasure, `decodeFrame` (RESP2 and inline), end-to-end
   `wireReplay` agreement across RESP2 and inline encodings, nonempty suffix
   preservation on rejected arguments, excess timestamps failing (`none`), and
   fewer timestamps returning the exact remaining suffix.
3. **Pinned Redis 8.12.0 runtime evidence (independent of Lean)**
   ([probe_stream_clocked_wire.py](../../../../tests/servers/redis-data/probe_stream_clocked_wire.py),
   recorded under `[runtime_probes]` in
   [stream-clocked-wire.toml](stream-clocked-wire.toml)):
   finite empirical checks against the pinned Redis 8.12.0 Docker image
   (`docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`)
   covering 8 scenarios (`bare_auto`, `bare_ms`, `nomkstream_missing`,
   `nomkstream_existing`, `clock_sensitivity`, `compensation`, `wrong_type`,
   and `exhaustion`). As in the semantic probe, `TIME` bracketing bounds
   real-clock bare-`*` replies while far-future explicit IDs exercise
   compensation and `ID.max` exhaustion without host-clock manipulation; this
   is independent empirical evidence and does not extract raw Redis server time
   traces or prove C refinement.

```sh
lake build --wfail +Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Checks
lake env lean --run tests/servers/redis-data/ClockedGeneratedWireAxioms.lean
cd tests/servers/redis-data && python3 -B probe_stream_clocked_wire.py
```

## Typed clean-`EXEC` shared-snapshot replay (PR #8044)

[PR #8044](https://github.com/hiloopai/silmaril-lean/pull/8044)
([`3065e70a3b3a5c5e1282f7f6070121d142251974`](https://github.com/hiloopai/silmaril-lean/commit/3065e70a3b3a5c5e1282f7f6070121d142251974),
[stream-clocked-exec.toml](stream-clocked-exec.toml)) models typed clean-`EXEC`
shared-snapshot replay in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Basic.lean),
[Checks.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Checks.lean)).
Rather than introducing a new replay engine, it composes
`ClockedReplay.replayTrace` / `ClockedReplay.TraceResult`, `State.Legal`, and
`Data.TypedExec` (`TypedExec.batchLog`, `TypedExec.atomicWith`).

### Nonempty clean FIFO batch and one explicit outer snapshot

- **Typed generated-`XADD`-only nonempty clean FIFO batch:**
  `Batch` stores `head : Generated.Command` and `tail : List Generated.Command`,
  representing an already-admitted clean `MULTI` FIFO of generated-`XADD`
  commands (bare-`*`, `<ms>-*`, optional `NOMKSTREAM`). `Batch.toList` is
  always nonempty (`Batch.toList_ne_nil`) and `Batch.length` is always positive
  (`Batch.length_pos`). Because the tranche is typed-only, queue-time wire
  admission, `DISCARD`, and `WATCH` are outside this layer.
- **One explicit outer execution-unit snapshot distinct from queue origins:**
  A single `now : UInt64` is supplied once for the entire `EXEC` and replicated
  across every FIFO slot via
  `sharedTrace now batch := batch.toList.map (now, ·)`
  (`sharedTrace_length`, `sharedTrace_commands`, `sharedTrace_uniform`).
  Queued origin (the structural index `0, 1, …` in the client's FIFO) is kept
  separate from execution time (the shared outer `commandTimeSnapshot()`); no
  per-slot timestamp is supplied or permitted.

### Exact reply list, final store, and handler-error continuation

- **Executable runner and relational specification:**
  `execBatch now store batch` runs
  `ClockedReplay.replayTrace store (sharedTrace now batch)`, threading `store`
  through FIFO slots where each slot executes
  `slotStep now store cmd := Generated.step now store cmd` at the same `now`,
  and projects `(ops.map State.Op.resp, final)` (`execBatchFull` retains the
  full operation log; `execResponses` projects the reply list).
  `BatchResult now store₀ batch ops store₁` is defined as
  `ClockedReplay.TraceResult store₀ (sharedTrace now batch) ops store₁`, and
  `ExecResult now store₀ batch replies store₁` asserts the existence of `ops`
  satisfying `BatchResult` with `ops.map State.Op.resp = replies`.
- **Soundness, exact equivalence, and reply count:**
  - `execBatch_sound` proves `execBatchFull` satisfies `BatchResult`.
  - `execBatch_iff` proves
    `ExecResult now store₀ batch replies store₁ ↔ execResponses now store₀ batch = replies ∧ (execBatch now store₀ batch).2 = store₁`,
    so fixing `(now, store₀, batch)` uniquely determines both the exact reply
    list and the final store.
  - `execResponses_length` proves
    `(execResponses now store batch).length = batch.length`.
- **Handler errors continue:**
  Inner runtime errors (such as `WRONGTYPE` on a string key) and `NOMKSTREAM`
  missing-key `null` responses are preserved in their corresponding reply slots
  without aborting the batch; the failing slot leaves that key's store entry
  unchanged while subsequent slots continue executing against the threaded
  store.

### Outer atomic `EXEC` bridge (`execResult_iff_atomicWith`) and origin recovery (`originIndex_eq`)

- **Single atomic outer `EXEC` step (`execResult_iff_atomicWith`):**
  ```lean
  theorem execResult_iff_atomicWith (now : UInt64) (s : Store) (batch : Batch)
      (replies : List Response) (s' : Store) :
      ExecResult now s batch replies s' ↔
        TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now)) s
          (.exec batch.toList) (.exec replies) s'
  ```
  This bridges `ExecResult` to
  [`TypedExec.atomicWith`](../../../../Silmaril/Servers/Redis/Data/TypedExec/Defs.lean),
  proving that the shared-snapshot FIFO executes as a single atomic outer
  `EXEC` transition (with no intervening commands and matching reply length)
  rather than merely naming it atomic.
- **General origin recovery (`originIndex_eq`):**
  `originIndex ops i := (ops[i]?).map (·.req.2)` projects out the shared
  snapshot to recover the queued command at slot `i`. `originIndex_eq` proves
  universally that for any `ops` satisfying
  `BatchResult now store₀ batch ops store₁` and any `i : Nat`,
  `originIndex ops i = batch.toList[i]?` (yielding `some cmd` in bounds and
  `none` past the end of the batch).

### Clock erasure and the disallowed independent-slot-times example

- **Batch clock erasure (`batchClockInsensitive`, `clockInsensitive_batch`):**
  `batchClockInsensitive batch` (decidable) holds when every command in
  `batch.toList` satisfies `ClockedReplay.isClockInsensitive cmd = true` (for
  example, a batch of `<ms>-*` commands). `clockInsensitive_batch` proves that
  for any such batch and any two shared snapshots `now₁`, `now₂`,
  `execBatch now₁ store batch = execBatch now₂ store batch`.
- **Disallowed independent-slot-times counterexample (`independentTrace`):**
  Replicating one `now` across slots is a genuine semantic constraint, not an
  implementation detail. `independentTrace timestamps commands := timestamps.zip commands`
  assigns each slot its own timestamp. In
  [`ClockedExec/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Checks.lean),
  two bare-`*` `XADD`s to the same empty key under `independentTrace [5, 10]`
  produce `[(5, 0), (10, 0)]`, whereas under the shared-snapshot model
  `execResponses 5` produces `[(5, 0), (5, 1)]` and `execResponses 10` produces
  `[(10, 0), (10, 1)]` (`(5, 1) ≠ (10, 0)` and `(10, 0) ≠ (5, 0)`). Thus
  independent per-slot times admit a reply pair that no single shared snapshot
  can produce.

### Typed clean-`EXEC` evidence classes (strictly separated)

1. **Lean guarantees (universal theorems and separate concrete kernel witnesses):**
   - **Universal theorems**
     ([Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Thms.lean),
     proved in
     [Proofs/Basic.lean](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Basic.lean),
     axiom-audited by
     [ClockedExecAxioms.lean](../../../../tests/servers/redis-data/ClockedExecAxioms.lean)):
     all six public theorems (`execBatch_sound`, `execBatch_iff`,
     `execResponses_length`, `clockInsensitive_batch`,
     `execResult_iff_atomicWith`, `originIndex_eq`) depend only on standard
     Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`
     and no `native_decide`.
   - **Concrete kernel-checked witnesses**
     ([Checks.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Checks.lean)):
     finite `rfl` / `decide` examples—distinct from the universal theorems
     above—covering sequential bare-`*` on one empty stream, two fresh keys
     sharing one millisecond directly, `WRONGTYPE` error preservation and store
     continuation, the `independentTrace [5, 10]` counterexample, `<ms>-*`
     clock erasure (`0` vs. `999`), nonempty batch and reply-length invariants,
     in-bounds and out-of-bounds origin indexing, `NOMKSTREAM` missing-key
     `null` continuation, concrete forward/backward/`iff` instances of
     `execResult_iff_atomicWith`, and concrete corollaries of `originIndex_eq`.
2. **Redis 8.12.0 source audit (pinned at `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`; not C refinement):**
   Recorded under `[sources.*]` and `[exec_time_sharing]` in
   [stream-clocked-exec.toml](stream-clocked-exec.toml):
   - `commandTimeSnapshot()` ([`src/server.c` lines 263–277][server-c-snap])
     returns `server.cmd_time_snapshot`.
   - `enterExecutionUnit` ([`src/server.c` lines 1450–1462][server-c-enter])
     guards snapshot capture on `server.execution_nesting == 0`; in `call()`
     ([`src/server.c` lines 4222–4290][server-c-call]), the outer `EXEC` call
     transitions `0 → 1` (taking one snapshot) while each inner queued `call()`
     transitions `1 → 2` (skipping refresh).
   - `execCommand` ([`src/multi.c` lines 127–257][multi-c-exec]) iterates
     `c->mstate.commands[j]` in FIFO submission order (`0 … count - 1`) and
     records per-handler errors (e.g., `WRONGTYPE`) in the reply array without
     aborting the batch.
   - `streamNextID` ([`src/t_stream.c` lines 349–358][t-stream-nextid]) reads
     `commandTimeSnapshot()` for bare-`*` ID derivation.
   - **Audit narrowing:** This source audit is specific to the stream `XADD`
     path; other Redis handlers reading `commandTimeSnapshot()` (such as key
     expiry) also share the outer snapshot in C but are not modeled here, and
     the source audit is not a C refinement proof.
3. **Finite runtime observations (independent of Lean):**
   [`tests/servers/redis-data/probe_stream_clocked_exec.py`](../../../../tests/servers/redis-data/probe_stream_clocked_exec.py)
   (recorded under `[runtime_probes]` in
   [stream-clocked-exec.toml](stream-clocked-exec.toml)) runs six finite
   scenarios against the pinned Redis 8.12.0 Docker image
   `docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`:
   `shared_snapshot_bare_auto` (5 bare-`*` `XADD`s to one key bracketed by
   queued `TIME` commands, asserting one shared millisecond bounded by `TIME`
   and consecutive sequences `0..4`), `shared_snapshot_two_keys` (two fresh
   keys both receiving `(now, 0)` at the same millisecond),
   `inner_error_continues` (`WRONGTYPE` preserved, string key intact,
   subsequent `XADD` succeeds), `nomkstream_in_exec` (`NOMKSTREAM` on a missing
   key returns `null`, key remains absent, subsequent `XADD` succeeds),
   `ms_star_in_exec` (far-future `99999999999999-*` seeds the stream past
   current time so bare-`*` compensates via successor without wall-clock
   sleeps), and `deterministic_replay` (3 independent trials showing the same
   single-millisecond consecutive-sequence pattern). Equal milliseconds are
   established structurally and bounded by `TIME` rather than via wall-clock
   sleeps; these finite probes are independent of Lean and do not prove C
   refinement.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Checks
lake env lean --run tests/servers/redis-data/ClockedExecAxioms.lean
cd tests/servers/redis-data && python3 -B probe_stream_clocked_exec.py
```

## Wire clean-`EXEC` generated-`XADD` replay (PR #8982)

[PR #8982](https://github.com/hiloopai/silmaril-lean/pull/8982)
([`20e5046803468133dfa875379224924e3d7cf151`](https://github.com/hiloopai/silmaril-lean/commit/20e5046803468133dfa875379224924e3d7cf151),
[stream-clocked-exec-wire.toml](stream-clocked-exec-wire.toml)) adds a narrow
wire clean-`EXEC` replay profile in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Basic.lean),
[Checks.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Checks.lean)).
It composes `Redis.Wire.readFrame`, `StreamArgv.ClockedGenerated.decodeLog`,
and `ClockedExec.execBatch` without adding a new execution engine or
generalizing transaction dispatch.

### Bounded caller-supplied prefix and both wire encodings

- **Accepted prefix (`PrefixSpec`, `decodePrefix`):** a bounded caller-supplied
  clean transaction prefix consists of:
  1. One bare `MULTI` frame (`isMulti`: single-word, case-insensitive `MULTI`),
     consumed by `readMulti`.
  2. A positive caller-supplied count `n` (`hn : 0 < n`) of generated-`XADD`
     frames decoded by `StreamArgv.ClockedGenerated.decodeLog`: each frame is
     `XADD key [NOMKSTREAM] (* | <ms>-*) field value [field value ...]` (bare
     `*` or canonical `<ms>-*`, with optional prefix `NOMKSTREAM`).
  3. One bare `EXEC` frame (`isExec`: single-word, case-insensitive `EXEC`),
     consumed by `readExec`.
- **Full FIFO matches both wire encodings:** `readMulti`,
  `StreamArgv.ClockedGenerated.decodeLog`, and `readExec` all read through
  `Redis.Wire.readFrame`, so both inline and RESP2 multibulk encodings are
  accepted in every position of the prefix (including mixed inline/RESP2
  framing within one transaction).
- **Exact count enforcement and exact suffix:** the supplied `n` must match the
  exact number of generated-`XADD` frames between `MULTI` and `EXEC`:
  - `n` too large (`EXEC` arrives early, fewer than `n` `XADD` frames) fails
    and returns `none`.
  - `n` too small (an extra `XADD` appears where `EXEC` is expected) fails and
    returns `none`.
  - Missing `MULTI`, non-generated-`XADD` commands in FIFO position, or an
    empty FIFO also return `none`.
  - Any bytes following the `EXEC` frame are returned verbatim as the exact
    `suffix`.

### Shared snapshot, inner slot replies only, and key theorems

- **One explicit shared snapshot:** `wireExecReplay store bytes n hn now`
  decodes the prefix into a nonempty `ClockedExec.Batch` (`head :: tail` of
  length `n > 0`) and calls `ClockedExec.execBatch now store batch` with the
  single explicitly supplied `now : UInt64` replicated across every FIFO slot.
- **Inner slot replies only (no wire envelope):** `wireExecReplay` returns
  `some (replies, finalStore, suffix)` where `replies : List Response` are the
  **`EXEC` inner slot replies only** from `ClockedExec.execBatch`. It does
  **not** model or emit wire reply framing (`+OK` for `MULTI`, `+QUEUED` for
  each queued command, or the `*N\r\n` / RESP-encoded slot reply envelope).
- **Relational equivalence and corollaries:**
  - `readMulti_iff`, `readExec_iff`, and `decodePrefix_iff` equate the
    executable frame/prefix decoders to `MultiFrame`, `ExecFrame`, and
    `PrefixSpec`.
  - `wireExecReplay_iff` establishes the end-to-end equivalence:
    ```lean
    theorem wireExecReplay_iff (store₀ : Store) (bytes : Bytes) (n : Nat) (hn : 0 < n)
        (now : UInt64) (replies : List Response) (store₁ : Store) (suffix : Bytes) :
        wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix) ↔
          WireExecSpec store₀ bytes n now replies store₁ suffix
    ```
    where `WireExecSpec` combines `PrefixSpec`, the nonempty decoded FIFO of
    length `n`, and `ClockedExec.ExecResult`.
  - `wireExec_atomicWith` lifts `ClockedExec.execResult_iff_atomicWith`: any
    successful `wireExecReplay` yields a `PrefixSpec` witness and a single
    atomic outer `EXEC` step under
    `TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now))`.
  - `wireExec_fifoOrigin` lifts `ClockedExec.originIndex_eq`: any successful
    `wireExecReplay` yields a `PrefixSpec` witness, a legal `BatchResult`,
    exact reply extraction (`ops.map State.Op.resp = replies`), and full FIFO
    origin recovery (`∀ i, originIndex ops i = (head :: tail)[i]?`).

### Wire clean-`EXEC` evidence classes (strictly separated)

1. **Formal guarantees (universal Lean theorems):**
   All six public theorems in
   [`ClockedExec/Wire/Thms.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Thms.lean)
   (`readMulti_iff`, `readExec_iff`, `decodePrefix_iff`, `wireExecReplay_iff`,
   `wireExec_atomicWith`, `wireExec_fifoOrigin`), proved in
   [`Proofs/.../ClockedExec/Wire/Basic.lean`](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Basic.lean)
   and axiom-audited by
   [`WireClockedExecGeneratedAxioms.lean`](../../../../tests/servers/redis-data/WireClockedExecGeneratedAxioms.lean),
   use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
   with no `sorry` and no `native_decide`.
2. **Concrete witnesses (`Checks.lean`):**
   Separate from the universal theorems above,
   [`ClockedExec/Wire/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedExec/Wire/Checks.lean)
   contains 2 kernel-checked `example` witnesses (a concrete `Iff.rfl`
   statement and a concrete `wireExec_atomicWith` application) alongside 11
   elaboration-time `#guard` checks covering inline two-command bare-`*`
   `MULTI`/`EXEC` with retained suffix, RESP2 one-command bare-`*`
   `MULTI`/`EXEC`, mixed inline/RESP2 with `<ms>-*` and `NOMKSTREAM`, exact
   nonempty suffix retention, rejected prefixes (missing `MULTI`, `GET` inside
   transaction, empty FIFO), mismatched `n` in both directions (`EXEC` early /
   `n` too large, extra `XADD` / `n` too small), both-encoding same-trace
   agreement, and `<ms>-*` snapshot independence (`0` vs. `999`).
3. **Pinned Redis 8.12.0 source audit (not C refinement):**
   Recorded under `[sources.*]` in
   [stream-clocked-exec-wire.toml](stream-clocked-exec-wire.toml) at
   `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, extending the `src/server.c`,
   `src/multi.c`, and `src/t_stream.c` audit with `processInlineBuffer`
   ([`src/networking.c` lines 1690–1760][networking-c-inline]) and
   `processMultibulkBuffer`
   ([`src/networking.c` lines 1850–1950][networking-c-multibulk]), which both
   produce the same argv representation for `MULTI`/`EXEC` and queued commands.
   This is a source audit only, not a C refinement proof.
4. **Six finite pinned Redis 8.12.0 runtime probes (independent of Lean):**
   [`tests/servers/redis-data/probe_stream_clocked_exec_wire.py`](../../../../tests/servers/redis-data/probe_stream_clocked_exec_wire.py)
   (recorded under `[runtime_probes]` in
   [stream-clocked-exec-wire.toml](stream-clocked-exec-wire.toml)) runs six
   finite scenarios against the pinned Redis 8.12.0 Docker image
   `docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`:
   `inline_multi_exec` (inline `MULTI`/`EXEC` around two bare-`*` `XADD`s to
   distinct keys sharing one millisecond and `seq = 0`), `resp2_multi_exec`
   (RESP2 `MULTI`/`EXEC` around one bare-`*` `XADD`), `mixed_framing` (RESP2
   `MULTI` + inline `XADD` + inline `EXEC`), `nomkstream_wire` (`NOMKSTREAM` on
   a missing key returning `null` in the `EXEC` array while a second `XADD`
   succeeds), `ms_star_wire` (`100-*` via wire `MULTI`/`EXEC` yielding
   `100-0`), and `both_encoding_same_trace` (inline and RESP2 transactions with
   the same `XADD` producing the same structural `seq = 0` result). On the live
   socket these probes also check Redis's `+OK`/`+QUEUED`/array replies
   (outside the Lean model's inner-slot-reply API); they are independent finite
   empirical checks and do not prove C refinement.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Checks
lake env lean tests/servers/redis-data/WireClockedExecGeneratedAxioms.lean
cd tests/servers/redis-data && python3 -B probe_stream_clocked_exec_wire.py
```

## Mixed standalone wire replay (PR #9039)

[PR #9039](https://github.com/hiloopai/silmaril-lean/pull/9039)
([`af6b3df64a99fe3ff6aa8f42a955ea0af69ae5aa`](https://github.com/hiloopai/silmaril-lean/commit/af6b3df64a99fe3ff6aa8f42a955ea0af69ae5aa),
[stream-clocked-replay-mixed.toml](stream-clocked-replay-mixed.toml)) adds a
mixed standalone wire replay profile in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Basic.lean),
[Checks.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Checks.lean)).
It combines clocked generated `XADD` (`StreamArgv.ClockedGenerated.decode`:
bare `*` or canonical `<ms>-*`, optional `NOMKSTREAM`) with clock-free base
`WireHistory` commands (lists, hashes/counted hashes, and sets) on a single
shared `Data.Store`, with no transactions (`MULTI`/`EXEC`).

### Argv-byte routing, timestamp-only schedule, and shared-store type conflicts

- **Router classifies from command bytes (`classifyArgv`, `decode_disjoint`):**
  Each wire frame is parsed by `Redis.Wire.readFrame` (admitting both inline
  and RESP2 multibulk encodings), and `classifyArgv (argv : List Bytes) : Option Classified`
  determines the command family strictly from the decoded command bytes—never
  from a caller-supplied family tag:
  - It tries `StreamArgv.ClockedGenerated.decode argv` first (`some (.ok cmd)`
    → `some (.generated cmd)`; `some (.error _)` → `none`).
  - Only when `ClockedGenerated.decode argv = none` does it fall back to
    `WireHistory.decode argv` (`.ok request` → `some (.legacy request)`;
    `.error _` → `none`).
  - `decode_disjoint` proves that whenever `WireHistory.decode argv = .ok request`,
    `StreamArgv.ClockedGenerated.decode argv = none` (by command-name
    disjointness: `WireHistory.dispatch?` returns `none` on the `XADD` token),
    so the two decoders never both claim the same argv.
- **External schedule supplies timestamp only; legacy ignores it:**
  Both runners (`wireReplay` and `listReplay`) take an external schedule of
  type `List UInt64`—one command-time snapshot `now` per frame consumed.
  Generated `XADD` frames execute `Generated.step now store cmd` using `now`,
  while legacy `WireHistory` frames ignore `now`.
- **Shared `Data.Store` and cross-family type conflicts:**
  Generated `XADD` and legacy `WireHistory` commands thread the same
  `Data.Store`. Writing a stream key with `XADD` and then issuing a list
  command (`RPUSH`, `LLEN`) on that key returns `.error .wrongType`; conversely,
  writing a hash key with `HSET` and then issuing `XADD` on that key returns
  `.error .wrongType`. Distinct keys coexist coherently across families in the
  final store.
- **Exact reply list, final store, and remaining suffix:**
  `decodeStep` / `listDecodeStep` return `Option (Response × Store × Bytes)`,
  and `wireReplay` / `listReplay` return
  `Option (List Response × Store × Bytes)`: when all `timestamps.length` frames
  decode and step, the runners return the exact response list, final `Store`,
  and exact unconsumed trailing byte `suffix`. Any framing error, unrecognized
  or malformed argv, or rejected step returns `none`.

### Unconditional `iff` on generated `XADD` + list commands (`listReplay_iff`, `listReplay_agrees`)

- **List-only restriction (`isListRequest`, `listDecodeStep`, `listReplay`):**
  `isListRequest : WireHistory.Request → Option Data.Lists.Request` accepts
  only `WireHistory.ofList` requests (`isListRequest_ofList : isListRequest (WireHistory.ofList req) = some req`)
  and rejects hash, counted-hash, and set requests (`none`). `listDecodeStep`
  uses the same `Redis.Wire.readFrame` + `classifyArgv` dispatch as
  `decodeStep`, executing `Generated.step now store cmd` on generated `XADD`
  and `Data.Lists.step limits store listReq` (functional and total) on list
  commands.
- **Unconditional equivalence (`listReplay_iff`):**
  `ListMixedTraceSpec` is the inductive relational specification whose `.xadd`
  constructor uses `Generated.step` and whose `.list` constructor uses
  `Data.Lists.step` directly (not an opaque wrapper around the runner).
  ```lean
  theorem listReplay_iff {limits : Limits} {store₀ : Store} {bytes : Bytes}
      {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
      {suffix : Bytes} :
      listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix) ↔
      ListMixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix
  ```
- **Bridge to the broader runner (`listReplay_agrees`, `wireReplay_list_complete`):**
  `listReplay_agrees` proves that whenever
  `listReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)`,
  the broader runner `wireReplay limits store₀ bytes timestamps` succeeds with
  the exact same `(replies, store₁, suffix)`. As a corollary,
  `wireReplay_list_complete` yields `wireReplay ... = some (replies, store₁, suffix)`
  from any `ListMixedTraceSpec` witness.

### Broader runner: sound only for executable legacy outcomes (`wireReplay_forward`)

- **Deterministic legacy step (`legacyStep`):**
  `wireReplay` dispatches legacy frames through `legacyStep limits store request`,
  which calls `WireHistory.stepWith limits store request []` (with an empty
  choice list) and extracts a concrete `Response` via `concretize` /
  `extractExact` (`Data.Hash.ReplySpec.exact` only).
  - On list requests, `legacyStep_list` proves `legacyStep` is total and equals
    `some (Data.Lists.step limits store request)`.
  - On deterministic hash/set commands whose `ReplySpec` is `.exact` and whose
    execution does not require choice witnesses (e.g., `HSET`), `legacyStep`
    returns `some (reply, next)`.
  - On choice-bearing hash/set operations—hash replies returning `.permutation`,
    `.randomField`, or `.sample` (e.g., `HGETALL`, `HKEYS`, `HVALS`,
    `HRANDFIELD`) and set commands requiring choice witnesses (e.g., `SPOP`,
    `SRANDMEMBER`)—`legacyStep` returns `none` and halts replay.
- **Soundness only (not complete across choice-bearing hash/set operations):**
  `legacyStep_sound` proves that any `legacyStep ... = some (reply, next)`
  satisfies `Data.AdmissibleHistory.atomic limits store request reply next`.
  Lifting this over a trace, `wireReplay_forward` proves:
  ```lean
  theorem wireReplay_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
      {timestamps : List UInt64} {replies : List Response} {store₁ : Store}
      {suffix : Bytes}
      (h : wireReplay limits store₀ bytes timestamps = some (replies, store₁, suffix)) :
      MixedTraceSpec limits store₀ bytes timestamps replies store₁ suffix
  ```
  where `MixedTraceSpec` uses `Generated.step` on `.xadd` frames and the full
  relational `Data.AdmissibleHistory.atomic` on `.legacy` frames. Because
  `MixedTraceSpec` admits choice-bearing hash/set transitions that `legacyStep`
  rejects with `none`, `wireReplay` is **sound only** for executable legacy
  outcomes—it is **not** complete with respect to `MixedTraceSpec` across
  choice-bearing hash/set operations.

### Mixed standalone evidence classes (strictly separated)

1. **Universal Lean theorems**
   ([Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Thms.lean),
   proved in
   [Proofs/.../ClockedReplay/Mixed/Basic.lean](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Basic.lean),
   axiom-audited by
   [WireClockedReplayMixedAxioms.lean](../../../../tests/servers/redis-data/WireClockedReplayMixedAxioms.lean)):
   all eight public theorems (`decode_disjoint`, `legacyStep_list`,
   `legacyStep_sound`, `wireReplay_forward`, `wireReplay_list_complete`,
   `isListRequest_ofList`, `listReplay_iff`, `listReplay_agrees`) depend only
   on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
   no `sorry` and no `native_decide`.
2. **Concrete kernel-checked Lean witnesses (`Checks.lean`):**
   Separate from the universal theorems above and from live runtime probes,
   [`ClockedReplay/Mixed/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Checks.lean)
   contains kernel-checked `theorem` and `example` witnesses (`cbv`, `decide`,
   `rfl`, `rw`, and concrete applications of `wireReplay_forward`,
   `listReplay_iff.mp`, `listReplay_iff.mpr`, and `listReplay_agrees`) covering
   a 4-frame mixed trace with `WRONGTYPE` (`XADD s * f v`, `RPUSH s x` →
   `WRONGTYPE`, `HSET h f v` → `1`, `RPUSH q x` → `1`), reverse `WRONGTYPE`
   (`HSET h f v` then `XADD h * f v` → `WRONGTYPE`), legacy-only suffix reads
   (`LLEN s` → `WRONGTYPE`, `LLEN q` → `1`), inline vs. RESP2 same-trace
   equality, disjoint dispatch (`XADD` outside `WireHistory.dispatch?`;
   `RPUSH`/`HSET`/`LLEN` outside `ClockedGenerated.decode`), new vs. old syntax
   (bare-`*` claimed, explicit-ID `1-1` unclaimed, `RPUSH`/`HSET` accepted by
   `WireHistory.decode`), clock sensitivity (`1000-0 ≠ 2000-0`), nonempty
   trailing suffix (`PING\r\n`), concrete `wireReplay_forward`, both directions
   of `listReplay_iff` plus `listReplay_agrees` on a list-only mixed trace, and
   cross-family store coherence.
3. **Source references vs. actual pinned runtime probes:**
   - [stream-clocked-replay-mixed.toml](stream-clocked-replay-mixed.toml)
     records source references for `src/t_stream.c` (`streamNextID`,
     lines 349–358) and `src/networking.c` (`processInlineBuffer`,
     `processMultibulkBuffer`), while `src/t_list.c` and `src/t_hash.c` are
     recorded only as stubs (`sha256 = "stub"`, `lines = []`). This is not a C
     refinement proof.
   - **No dedicated pinned Redis 8.12.0 runtime probe** is included for this
     mixed standalone profile: [stream-clocked-replay-mixed.toml](stream-clocked-replay-mixed.toml)
     has no `[runtime_probes]` section and there is no mixed runtime probe
     script under `tests/servers/redis-data/`. The pinned Redis 8.12.0 Docker
     probes listed in the earlier sections cover only the standalone
     generated-`XADD`, wire generated-`XADD`, typed clean-`EXEC`, and wire
     clean-`EXEC` tranches—not mixed standalone replay.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Checks
lake env lean tests/servers/redis-data/WireClockedReplayMixedAxioms.lean
```

## Typed mixed clean-`EXEC` FIFO batch (PR #9710)

[PR #9710](https://github.com/hiloopai/silmaril-lean/pull/9710)
([`731859fe742658ab16dba2f983802c61c532e660`](https://github.com/hiloopai/silmaril-lean/commit/731859fe742658ab16dba2f983802c61c532e660),
[mixed-exec-batch.toml](mixed-exec-batch.toml)) adds a **typed** nonempty mixed
clean-`EXEC` batch layer in namespace
`Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec`
([Defs.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Defs.lean),
[Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Thms.lean),
[Proofs](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Basic.lean),
[Checks.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Checks.lean)).
It combines the PR #9039 shared-`Data.Store` generated-`XADD` + nonblocking-list
fragment with the `Data.TypedExec` clean-`EXEC` shared-snapshot pattern.

### Nonempty mixed FIFO, one supplied snapshot, and `WRONGTYPE` continuation

- **Explicit syntax guard (`MixedSlot`, `Batch`):**
  - `MixedSlot` has exactly two constructors:
    `.generated (cmd : Generated.Command)` and
    `.list (request : Data.Lists.Request)`.
    No hash, set, blocking list (`BLPOP`, `BLMOVE`, etc.), or nondeterministic
    command can appear in a slot. (On the standalone framing bridge below,
    `FramedSlots` further restricts `.generated` frames to
    `StreamArgv.ClockedGenerated.decode`—bare `*` and `<ms>-*` `XADD` with
    optional `NOMKSTREAM`—and `.list` frames to `WireHistory.ofList`, the 18
    nonblocking `ListArgv.Name` commands.)
  - `Batch` stores `head : MixedSlot` and `tail : List MixedSlot`, enforcing
    nonemptiness structurally (`Batch.toList_ne_nil`, `Batch.length_pos`).
    `TypedExec.Action.exec` takes a plain `List Req`, so nonemptiness is
    enforced at the `Batch` layer rather than in `TypedExec.Action`.
- **One supplied snapshot:**
  A single `now : UInt64` is supplied once for the entire `EXEC` batch.
  `slotStep limits now store` dispatches `.generated cmd` to
  `Generated.step now store cmd` (using `now` for bare-`*` stream ID
  derivation) and `.list request` to `Data.Lists.step limits store request`
  (ignoring `now`). Both handlers are total deterministic functions.
  `mixedExecBatch limits now store batch` runs `runSlots` over `batch.toList`,
  threading `store` sequentially in FIFO order at that same `now` and returning
  `(List Response × Store)`.
- **`WRONGTYPE` and later slots:**
  Both families operate on the same `Data.Store`. Cross-family type conflicts—a
  stream created by `XADD` followed by `RPUSH` on the same key, or a list
  created by `RPUSH` followed by `XADD` on the same key—record
  `.error .wrongType` in that slot's reply, leave the store unchanged at the
  failing slot, and continue executing all later slots against the threaded
  store.

### Exact `BatchResult` / `TypedExec.atomicWith` biconditional and list-only clock insensitivity

- **Exact relational/executable equivalence (`mixedExecBatch_iff`, `atomicWith_iff_mixedExecBatch`):**
  `slotAtomic limits now := State.Atomic.ofFun (slotStep limits now)` and
  `execAtomic limits now := TypedExec.atomicWith (slotAtomic limits now)`.
  `BatchResult limits now store₀ batch replies store₁` is defined as
  `batch.length = replies.length ∧ State.Legal (slotAtomic limits now) store₀ (TypedExec.batchLog batch.toList replies) store₁`,
  which is definitionally the `.exec` branch of `TypedExec.atomicWith`:
  - `mixedExecBatch_length` proves `(mixedExecBatch limits now store batch).1.length = batch.length`.
  - `mixedExecBatch_sound` proves `mixedExecBatch` satisfies `BatchResult`.
  - `mixedExecBatch_iff` proves `BatchResult limits now store₀ batch replies store₁ ↔ mixedExecBatch limits now store₀ batch = (replies, store₁)`.
  - `mixedExecBatch_atomicWith` proves `mixedExecBatch` satisfies `TypedExec.atomicWith (slotAtomic limits now) store₀ (.exec batch.toList) (.exec result.1) result.2`.
  - `atomicWith_iff_mixedExecBatch` gives the direct biconditional for
    arbitrary `replies` and `store₁`:
    ```lean
    theorem atomicWith_iff_mixedExecBatch (limits : Limits) (now : UInt64)
        (store₀ : Store) (batch : Batch) (replies : List Response) (store₁ : Store) :
        TypedExec.atomicWith (slotAtomic limits now) store₀
          (.exec batch.toList) (.exec replies) store₁ ↔
        mixedExecBatch limits now store₀ batch = (replies, store₁)
    ```
- **List-only clock insensitivity (`batchClockFree`, `clockFree_insensitive`):**
  `isClockSensitive : MixedSlot → Bool` returns `true` for `.generated _` and
  `false` for `.list _`, so `batchClockFree batch` (decidable) characterizes
  **list-only** batches (`∀ slot ∈ batch.toList, isClockSensitive slot = false`).
  `clockFree_insensitive` proves that whenever `batchClockFree batch` holds,
  `mixedExecBatch limits now₁ store batch = mixedExecBatch limits now₂ store batch`
  for any two timestamps `now₁`, `now₂`.

### Bridge to standalone `listReplay` (`FramedSlots`, `listReplay_of_framed`) vs. wire `MULTI`/`EXEC` parsing

- **Real structural framing witness (`FramedSlots`):**
  `FramedSlots : Bytes → List MixedSlot → Bytes → Prop` is an inductive
  property of the byte stream alone—it does **not** assume replay success:
  - `.nil suffix : FramedSlots suffix [] suffix`
  - `.generated`: `Redis.Wire.Frame wire argv`,
    `StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)`, and
    `FramedSlots rest slots suffix`
  - `.list`: `Redis.Wire.Frame wire argv`,
    `WireHistory.decode argv = .ok (WireHistory.ofList request)`, and
    `FramedSlots rest slots suffix` (using `decode_disjoint` so
    `ClockedGenerated.decode` does not claim list frames).
- **Bridge theorem (`listReplay_of_framed`):**
  ```lean
  theorem listReplay_of_framed (limits : Limits) (now : UInt64) (store : Store)
      (batch : Batch) (bytes suffix : Bytes) (hf : FramedSlots bytes batch.toList suffix) :
      ClockedReplay.Mixed.listReplay limits store bytes (List.replicate batch.length now) =
        some ((mixedExecBatch limits now store batch).1,
              (mixedExecBatch limits now store batch).2,
              suffix)
  ```
  Under `FramedSlots`, replaying the standalone per-slot frames with PR #9039's
  `listReplay` at the repeated timestamp `List.replicate batch.length now`
  yields the exact same replies and final store as `mixedExecBatch`, plus the
  exact untouched `suffix`.
- **Strict boundary between typed atomic `EXEC`, standalone framing, and wire transaction parsing:**
  - `mixedExecBatch` / `atomicWith_iff_mixedExecBatch` is a **typed** clean-`EXEC`
    layer over an already-constructed `Batch`.
  - `listReplay_of_framed` connects that typed batch to **standalone per-slot
    wire framing** (`ClockedReplay.Mixed.listReplay`) at a repeated timestamp.
  - **Wire transaction (`MULTI ... EXEC`) envelope parsing is not provided** in
    PR #9710: there is no mixed wire `MULTI`/`EXEC` parser here (unlike
    PR #8982's generated-`XADD`-only `ClockedExec.Wire`), and the typed batch
    transition does not model concurrent client interleaving, dirty queues,
    `WATCH`, `DISCARD`, or nondeterministic commands.

### Typed mixed clean-`EXEC` evidence classes (strictly separated)

1. **Universal Lean theorems**
   ([Thms.lean](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Thms.lean),
   proved in
   [Proofs/.../Mixed/Exec/Basic.lean](../../../../Silmaril/Proofs/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Basic.lean),
   axiom-audited by
   [MixedExecBatchAxioms.lean](../../../../tests/servers/redis-data/MixedExecBatchAxioms.lean)):
   all seven public theorems (`mixedExecBatch_length`, `mixedExecBatch_sound`,
   `mixedExecBatch_atomicWith`, `mixedExecBatch_iff`, `clockFree_insensitive`,
   `atomicWith_iff_mixedExecBatch`, `listReplay_of_framed`) depend only on
   standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
   `sorry` and no `native_decide`.
2. **Concrete kernel-checked Lean witnesses (`Checks.lean`):**
   Separate from the universal theorems above and from live runtime probes,
   [`ClockedReplay/Mixed/Exec/Checks.lean`](../../../../Silmaril/Servers/Redis/Data/Stream/Generated/ClockedReplay/Mixed/Exec/Checks.lean)
   contains kernel-checked `theorem` and `example` witnesses (`cbv`, `decide`,
   `rfl`, and theorem applications) covering a 4-slot mixed batch with
   `WRONGTYPE` (`XADD s * f v` → `1000-0`, `RPUSH s x` → `WRONGTYPE`,
   `RPUSH q x` → `1`, `LLEN q` → `1`), clock sensitivity (`1000` → `1000-0` vs.
   `2000` → `2000-0`), a list-only clock-free batch (`0` vs. `9999` via
   `clockFree_insensitive`), final store threading (`s` stream, `q` list,
   `other` absent), batch reply length (`4`), reverse `WRONGTYPE` (`RPUSH` then
   `XADD` on `q`), `WRONGTYPE` store preservation, `mixedExecBatch_atomicWith`,
   both directions of `mixedExecBatch_iff`, and both directions of
   `atomicWith_iff_mixedExecBatch`. `Checks.lean` explicitly does **not**
   instantiate a concrete byte-level `FramedSlots` witness for
   `listReplay_of_framed` (which is proved generically in `Basic.lean`, while
   concrete wire framing is exercised in the `ClockedGenerated` and `Mixed`
   standalone suites).
3. **Pinned Redis 8.12.0 source reading vs. actual runtime probes:**
   - [mixed-exec-batch.toml](mixed-exec-batch.toml) records **source-reading**
     notes pinned at Redis 8.12.0 (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`):
     `src/t_stream.c` (`streamNextID`, lines 349–358, sha256 recorded),
     `src/server.c` (`enterExecutionUnit` line 1450, `call()` lines 4222–4290,
     recorded with `sha256 = "stub"`), `src/multi.c` (`execCommand` lines
     127–257, `sha256 = "stub"`), and `src/t_list.c` (`sha256 = "stub"`,
     `lines = []`). This is source reading only, not a C refinement proof.
   - **No dedicated pinned Redis 8.12.0 runtime probe** is included for
     `mixed-exec-batch`: [mixed-exec-batch.toml](mixed-exec-batch.toml) has no
     `[runtime_probes]` section and there is no mixed-`EXEC` runtime probe
     script under `tests/servers/redis-data/`.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Checks
lake env lean tests/servers/redis-data/MixedExecBatchAxioms.lean
```

## Exclusions and scope boundaries

Recorded under `[excluded]` in [stream-clocked-replay.toml](stream-clocked-replay.toml),
[stream-clocked-wire.toml](stream-clocked-wire.toml),
[stream-clocked-exec.toml](stream-clocked-exec.toml),
[stream-clocked-exec-wire.toml](stream-clocked-exec-wire.toml),
[stream-clocked-replay-mixed.toml](stream-clocked-replay-mixed.toml), and
[mixed-exec-batch.toml](mixed-exec-batch.toml), the
following remain **outside PR #7932, PR #8008, PR #8044, PR #8982, PR #9039, and PR #9710**:

- **Transaction lifecycle, wire mixed `MULTI`/`EXEC`, dirty queues, general dispatch, and wire reply encoding:**
  PR #8982 (`ClockedExec.Wire`) covers only the narrow bounded clean-transaction
  prefix (`MULTI` + positive supplied count `n` of generated `XADD` + `EXEC`)
  in inline/RESP2 encodings returning inner slot replies only; PR #9039
  (`ClockedReplay.Mixed`) is strictly standalone with no `MULTI`/`EXEC`
  wrapping; and PR #9710 (`ClockedReplay.Mixed.Exec`) is **typed-only** with a
  structural bridge (`listReplay_of_framed`) to standalone per-slot framing and
  **no** wire `MULTI ... EXEC` envelope parsing. Dirty queues, `WATCH`,
  `DISCARD`, queue-time admission errors (arity, ACL), general transaction
  dispatch or refactor, wire mixed-family `EXEC` parsing, nondeterministic
  hash/set or blocking-list commands inside `EXEC`, explicit-ID `XADD` inside
  `ClockedExec` / `ClockedExec.Wire`, wire reply envelope encoding (`+OK`,
  `+QUEUED`, `*N\r\n`, or RESP-encoded slot replies), and a full connection
  machine (multi-client, pipeline) are not covered.
- **Broader wire profiles, parser scope, and choice-bearing legacy completeness:**
  Neither `StreamArgv.ClockedGenerated` (PR #8008) nor `ClockedReplay.Mixed`
  (PR #9039) is a full Redis command parser or full coverage profile:
  - `StreamArgv.ClockedGenerated` is a standalone generated-`XADD`-only serial
    prefix profile; it does not admit explicit IDs, trim options, other option
    orders, or other command families.
  - `ClockedReplay.Mixed` combines only `ClockedGenerated` generated `XADD`
    with base `WireHistory` (lists, hashes/counted hashes, sets); it excludes
    explicit-ID `XADD`, generated trim (`MAXLEN`/`MINID`), strings, sorted
    sets, bitmaps, keyspace, foundation, and other command families. Moreover,
    its broader runner `wireReplay` is sound only for executable deterministic
    legacy outcomes (`wireReplay_forward`) and is not complete across
    choice-bearing hash/set operations (`HGETALL`, `HKEYS`, `HVALS`,
    `HRANDFIELD`, `SPOP`, `SRANDMEMBER`).
  - The broader `StreamArgv`, `WireHistory.Streams`, and `WireExec.Streams`
    profiles still do not admit bare-`*` (the separately named generated-aware
    profile in [wire-streams.md](wire-streams.md) covers clock-free `<ms>-*`
    only). Explicit-ID `XADD` inside `EXEC` is also not modeled in
    `ClockedExec`.
- **Full client scheduling / concurrent interleaving:** standalone replay
  consumes a predefined serial order with externally supplied timestamps, and
  `ClockedExec` / `ClockedReplay.Mixed.Exec` model a single atomic outer `EXEC`
  batch at one supplied snapshot; concurrent client interleaving across `EXEC`
  boundaries, multi-client scheduling, reordered schedules, and a general
  transaction refactor remain outside these tranches (the serial order cut
  boundary is witnessed in `ClockedGenerated/Checks.lean`).
- **Raw Redis time-trace extraction:** timestamps are explicit `UInt64` /
  `List UInt64` inputs supplied to `replayTrace` / `wireReplay` / `execBatch`,
  not extracted from live Redis wire captures or server internals.
- **Key-expiry integration:** `ClockedStore.Database` and
  `ClockedSession.Millis` unification are not covered.
- **Generated trimming, `Data.Sequential` routing, and scripts:** bare-`*` or
  `<ms>-*` combined with `MAXLEN`/`MINID`, `Data.Sequential` routing of
  bare-`*`, and `EVAL`/script atomicity remain outside scope.
- **Redis C refinement** (unproved).

[server-h-mstime]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.h#L47
[server-c-snap]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L263-L277
[server-c-enter]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1450-L1462
[server-c-call]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4222-L4290
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L127-L257
[t-stream-nextid]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_stream.c#L349-L358
[networking-c-inline]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L1690-L1760
[networking-c-multibulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L1850-L1950
