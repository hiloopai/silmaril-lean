# Outcome-relation shapes, refinement lattices, and choice-trace VMs

This document explains why the Redis semantic kernel is modeled as an **outcome relation** rather than a single deterministic function, why the **inclusion lattice on single commands** does not settle **mixed API sequences**, and how an executable **finite choice-trace VM** achieves **soundness and existential completeness** without enumerating all possible result values. All Redis-specific interfaces below are **Proposed**.

## 1. Outcome-relation shapes

Even for a single-primary Redis instance, commands exhibit legitimate semantic nondeterminism:

- **Unordered collections:** `SMEMBERS`, `HKEYS`, `HVALS`, `HGETALL`, `KEYS`, `SCAN` may return elements in any permutation of the logical set/map (hash-table iteration order is an implementation detail).
- **Random selection:** `RANDOMKEY`, `SRANDMEMBER`, `SPOP`, `HRANDFIELD`, `ZRANDMEMBER` select an arbitrary element from the keyspace/collection (or return `null` when empty).
- **Time and expiry:** `EXPIRE`, `PEXPIRE`, `TTL`, `PTTL`, `TIME`, and lazy expiry during reads depend on monotonic wall/server clock ticks between commands.
- **Resource & policy choices (later stages):** Eviction under `maxmemory` policies (`allkeys-lru`, `volatile-random`, etc.) or OOM rejection.

Consequently, the core semantics must be relational rather than strictly functional. Matching existing Silmaril operational patterns—[`Silmaril.Semantics.Operational.Policy`](../../../Silmaril/Semantics/Operational/Policy/Defs.lean), [`Silmaril.Semantics.Operational.Program`](../../../Silmaril/Semantics/Operational/Program/Defs.lean), and [`Silmaril.Servers.State.Atomic`](../../../Silmaril/Servers/State/Defs.lean)—we distinguish four outcome shapes:

| Shape | Mathematical form | Appropriate for | Crucial distinction |
| --- | --- | --- | --- |
| **1. Deterministic step** | `State → Cmd → Reply × State` | Pure deterministic core subset (`GET`, `SET`, `DEL`, `INCR`, `LPUSH`, `LPOP` without time/randomness) | Embeds into Shape 2 via `Atomic.ofFun` (cf. [`Silmaril.Servers.State`](../../../Silmaril/Servers/State/Defs.lean)). |
| **2. Atomic outcome relation** | `State → Cmd → Reply → State → Prop` | Full single-command Redis semantics including `SPOP`, `RANDOMKEY`, permutation-invariant `SMEMBERS`, clock-stepping TTLs | Directly matches `Silmaril.Servers.State.Atomic` and `Silmaril.Servers.Machine` ([Core](../../../Silmaril/Servers/Core/Defs.lean)). |
| **3. Error-classified outcome** | `Outcome (Except CmdError (Reply × State))` (or `Reply` carrying `.error`) | Separating normal replies, defined Redis errors (`-ERR`, `-WRONGTYPE`), traps, and UB | Following [opsem-programs.md](../opsem-programs.md): a Redis `-WRONGTYPE` or `-ERR` is a **defined returned reply**, NOT a trap and NOT UB. |
| **4. Policy-gated `WithUB` relation** | `WithUB State Obs` (`step`, `observe`, `ub`) | Scoped fragments with explicit out-of-scope / unmodeled commands, memory limits, or container runtime policies | UB is an explicit predicate, never silent absence of transitions (cf. [`WithUB`](../../../Silmaril/Semantics/Operational/Policy/Defs.lean), [containers.md](../containers.md)). |

Keeping **defined protocol/command errors** distinct from **unmodeled commands / UB** is mandatory: if an unmodeled command were silently given no transitions, a safety proof ("every reachable run satisfies `φ`") would hold vacuously on it—the exact failure mode prevented by `WithUB` and `Containers.Precondition.vpre`.

---

## 2. Inclusion lattice vs mixed API sequences

### The single-command inclusion lattice

Fix a state space `σ`, command type `Cmd`, and reply type `Reply`. Single-command outcome relations `R : σ → Cmd → Reply → σ → Prop` form a **complete lattice** under pointwise inclusion:

```
R₁ ⊑ R₂   :⇔   ∀ s c r s', R₁ s c r s' → R₂ s c r s'
```

- **Refinement (`R₁ ⊑ R₂`):** Every `(r, s')` that implementation `R₁` can produce on `(s, c)` is permitted by specification `R₂`.
- **Meet (`R₁ ⊓ R₂`):** Intersection—an outcome must satisfy both specifications simultaneously.
- **Join (`R₁ ⊔ R₂`):** Union—an outcome may come from either specification.
- **Top / Bottom:** `⊤` permits every `(r, s')` (vacuous spec); `⊥` permits none (infeasible / empty relation—refines every spec vacuously for safety, so non-vacuity / totality must be proved separately!).
- **With explicit UB:** As [`Silmaril.Semantics.Operational.Determinism`](../../../Silmaril/Semantics/Operational/Determinism/Defs.lean) ([guide](../opsem-determinism.md)) makes explicit, there are **two** distinct orders once UB is present:
  - Uniform inclusion (`WithUB.Included`): ordinary steps, observations, and UB all grow in the same direction.
  - Permissive order (`WithUB.Permits`): more ordinary behavior and **less** immediate UB (its join takes the union of ordinary behavior and the **intersection** of UB).
  - Neither equals guarded safe refinement (`HasOpSem.Refines`: no new reachable UB and inclusion of finite outcomes).

**Worked example (single-command lattice on `SMEMBERS`):**
For a state where key `s` holds set `{"a", "b"}`:
1. `R_sorted` (deterministic sorted-byte implementation): allows only `(["a", "b"], s)`.
2. `R_perm` (standard Redis spec): allows any list that is a permutation of `{"a", "b"}`, i.e., `(["a", "b"], s)` and `(["b", "a"], s)`.
3. `R_typeSafe` (coarse safety spec): allows any array of bulk strings with state unchanged.

Here `R_sorted ⊑ R_perm ⊑ R_typeSafe`: every deterministic list order refines the permutation spec, which refines the type-safety spec.

### Why single-command inclusion does not settle mixed API sequences

Pointwise refinement on isolated commands—or taking the meet/union of independent per-command specifications—is **insufficient** when reasoning about **mixed multi-command API sequences**. Three concrete mechanisms break naive single-command lifting:

1. **Hidden state and cross-command invariants:**
   Suppose spec `S_kv` specifies `GET`/`SET` over a pure string map `Key → Option Bytes`, and spec `S_list` specifies `LPUSH`/`LPOP` over a list map `Key → Option (List Bytes)`. Combining them naively by independent product assumes disjoint keyspaces. On a **shared** Redis keyspace, the mixed sequence:
   ```
   SET k "hello"  →  +OK
   LPUSH k "x"    →  -WRONGTYPE ...
   GET k          →  $5\r\nhello\r\n
   ```
   and the empty-container sequence:
   ```
   LPUSH k "x"    →  :1
   LPOP k         →  $1\r\nx\r\n
   SET k "hello"  →  +OK   (succeeds only because LPOP deleted k!)
   ```
   cannot be verified by checking `S_kv` and `S_list` in isolation; the combined state invariant must enforce unified key ownership, `WRONGTYPE` rejection, and empty-container deletion across all command families.

2. **Abstraction loss under mixed observations (state-view coarsening):**
   Suppose two specifications `A` and `B` agree on all single-command `GET`/`SET` outcomes when started from clean states, so `A_getset = B_getset`. Now mix in `EXPIRE` or `INCR`:
   - If `A` forgets `expireAtMs` on `SET` (keeping an old TTL) while `B` clears `expireAtMs` on `SET` (Redis semantics unless `KEEPTTL` is given), `A` and `B` still agree on every single `SET` reply (`+OK`), and on every `GET` from a TTL-free state—yet they diverge on the mixed 3-step sequence `SET k v` → `EXPIRE k 10` → `SET k v2` → `TTL k` (`-1` in Redis vs `≤ 10` in the buggy model).
   - Similarly, two `SPOP` implementations that both refine `R_spop` pointwise ("return any member and remove it") can have **different** behavior when mixed with `SADD` and `SISMEMBER` if one drops an element without removing it from the state or fails to delete the empty key before a subsequent `SET`.

3. **Connection-scoped / multi-step protocol state (`MULTI`/`EXEC`/`WATCH`, `SCAN`):**
   `WATCH k`, `MULTI`, `INCR k`, `EXEC` is a **session-level** mixed sequence whose meaning depends on per-connection queued commands and dirty-key flags mutated by *other* connections between `WATCH` and `EXEC`. A single-command lattice on the bare keyspace cannot even express `EXEC`'s outcome without lifting the state space to `(Keyspace × ConnectionStates)` (or modeling it at the server-trace level via `Silmaril.Servers.Core`).

**Design rule for the formalization:**
- Use the single-command inclusion lattice `R₁ ⊑ R₂` to relate **implementations and abstractions of the same shared state space** (where relational composition lifts `R₁ ⊑ R₂` to `Seq(R₁) ⊑ Seq(R₂)` by induction on command sequences, provided the state space and transition invariants match!).
- Whenever two specs use *different* state representations (e.g., an abstract map vs a concrete `BytesMap` with expiry table, or a single-command spec vs a connection-buffered `MULTI` spec), prove an explicit **simulation / abstraction relation** (cf. [`Silmaril.Servers.State.Abstraction`](../../../Silmaril/Servers/State/Defs.lean) and [`Silmaril.Semantics.Operational.Projection`](../../../Silmaril/Semantics/Operational/Projection/Defs.lean)) rather than claiming pointwise inclusion alone settles mixed sequences.

---

## 3. Finite choice-trace VM: soundness and existential completeness

### Why complete successor enumeration does not scale to Redis

In [`Silmaril.Semantics.Operational.Execution`](../../../Silmaril/Semantics/Operational/Execution.lean), an `Enumerator lts` requires a computable function `next : State → List (Label × State)` satisfying `(a, t) ∈ next s ↔ lts.Tr s a t`. That contract is ideal for small finite-branching LTSs, but **breaks down** for a general Redis reference VM for two reasons:

1. **Infinite or unbounded branching:** Clock advancement (`nowMs' ≥ nowMs`), open client payloads (`ByteArray`), arbitrary cursor values for `SCAN`, or arbitrary server-side random seeds have infinitely many admissible next states from a single configuration. No finite `List` can enumerate them all.
2. **Combinatorial blowup even when finite:** `SMEMBERS` on a set of size `n` has `n!` valid permutation replies; enumerating all `n!` lists inside a Lean kernel executable VM is unusable even for `n = 12`.

### The finite choice-trace VM pattern (Proposed)

Instead of enumerating all admissible outcomes, parameterize the executable VM by an explicit **finite choice witness** `Choice` supplied alongside each command (mirroring `Schedule` in [`Silmaril.Machine.MulticoreVM`](../../../Silmaril/Machine/MulticoreVM/Defs.lean) and certificate-backed `Oracle` in [`Silmaril.Semantics.Operational.Determinism.Fuel`](../../../Silmaril/Semantics/Operational/Determinism/Fuel/Defs.lean)):

```text
-- Proposed conceptual interface (not yet in Lean):
--   Choice :=
--     | det                              -- deterministic command (no choice needed)
--     | pickBytes (b : ByteArray)        -- witness for RANDOMKEY / SPOP / SRANDMEMBER
--     | permOrder (xs : List ByteArray)  -- witness permutation for SMEMBERS / HKEYS / KEYS
--     | tickTo (nextNowMs : Nat)         -- monotonic clock advance witness (nextNowMs ≥ state.nowMs)
--     | ...
--
--   stepVM  : State → Cmd → Choice → Option (Reply × State)
--   runVM   : State → List (Cmd × Choice) → Option (List Reply × State)
```

Crucially, `stepVM` **validates** the supplied choice against the current state (returning `none` if the witness is invalid—for instance, `pickBytes b` when `b` is not in the set, `permOrder xs` when `xs` is not a permutation of the set's elements, or `tickTo t` when `t < state.nowMs`). It **never** enumerates all keys, all permutations, or all timestamps.

### Soundness and existential completeness (no value enumeration needed)

Let `RelSteps s cmds replies s'` denote the multi-step relational semantics (lifting single-command `RelStep` across a finite list `cmds : List Cmd`). The two core meta-theorems for the choice-trace VM (Proposed obligations—not yet proved) have the exact shape:

1. **Soundness:**
   For every initial state `s`, finite command-and-choice trace `τ : List (Cmd × Choice)`, replies `rs`, and final state `s'`:
   > If `runVM s τ = some (rs, s')`, then `RelSteps s (τ.map Prod.fst) rs s'`.

   *Why this is useful:* Running `runVM` on a concrete trace (in Lean via kernel evaluation or as an extracted reference oracle against a live `redis-server`) immediately yields a **certified relational witness** that the observed trace is allowed by the specification.

2. **Existential completeness (for finite traces):**
   For every initial state `s`, finite command list `cmds`, replies `rs`, and final state `s'`:
   > If `RelSteps s cmds rs s'`, then **there exists** a finite choice trace `τ : List (Cmd × Choice)` with `τ.map Prod.fst = cmds` such that `runVM s τ = some (rs, s')`.

   *Why no enumeration of all result values is needed:* Existential completeness is proved **by structural induction on the derivation `RelSteps`**, constructing the exact `Choice` element directly from the relational proof witness at each step!
   - When `RelStep` uses `b ∈ set` for `SPOP`, the completeness proof supplies `Choice.pickBytes b`; `stepVM` checks `b ∈ set` (decidable!) and succeeds with the exact `(bulk b, set.erase b)`.
   - When `RelStep` uses `List.Perm xs set.toList` for `SMEMBERS`, the completeness proof supplies `Choice.permOrder xs`; `stepVM` checks permutation membership/uniqueness against `set` (decidable!) and returns `array (xs.map bulk)`.
   - When `RelStep` advances the clock to `t ≥ nowMs`, the completeness proof supplies `Choice.tickTo t`; `stepVM` checks `nowMs ≤ t` and updates `nowMs := t`.

   At no point does either `stepVM` or the completeness proof enumerate `ByteArray`, `Nat`, or all `n!` permutations!

### Worked example: `SPOP` and `TTL` under choice traces

Suppose `s₀` has `nowMs = 1000`, set `tags = {"red", "blue"}`, and string `k = "v"` with `expireAtMs = some 2000`.

- **Choice trace `τ₁`:**
  1. `(Cmd.spop "tags", Choice.pickBytes "blue")` → checks `"blue" ∈ {"red", "blue"}` ✓ → returns `$4\r\nblue\r\n`, `tags := {"red"}`.
  2. `(Cmd.get "k", Choice.tickTo 2500)` → checks `1000 ≤ 2500` ✓ → `expireAtMs = 2000 ≤ 2500` so `k` is expired → returns `nullBulk`, deletes `k`.
  - **Soundness** certifies that `[bulk "blue", nullBulk]` is a valid relational outcome of `[SPOP tags, GET k]` from `s₀`.
- **Invalid choice trace `τ_bad`:**
  - `(Cmd.spop "tags", Choice.pickBytes "green")` → `"green" ∉ {"red", "blue"}` → `stepVM` returns `none`. (Rejecting an invalid choice witness does **not** mean the command has UB or is stuck; it means that particular witness is inadmissible.)
- **Existential completeness in action:**
  - If a live `redis-server` returns `["red", "v"]` on `[SPOP tags, GET k]`, we do not ask the VM to enumerate all pairs `(elem, timestamp)`; we construct the witness `τ₂ = [(SPOP tags, pickBytes "red"), (GET k, tickTo 1500)]` and verify `runVM s₀ τ₂ = some ([bulk "red", bulk "v"], s₂)`.

### Material limits of existential completeness

Following the warnings in [opsem-determinism.md](../opsem-determinism.md) and [operational-finite-projection.md](../operational-finite-projection.md), keep four limits explicit:

1. **Finite traces only:** Existential completeness covers finite command sequences (`RelSteps`), not infinite runs, divergence, or liveness/fairness.
2. **May vs Must:** Running `runVM` on a specific choice trace establishes a `May` witness (one admissible outcome), never a `Must` property ("every execution satisfies `φ`") unless paired with determinism (`DetFrom`) or a universal proof over all choices.
3. **`none` is not UB:** `runVM s τ = none` means the supplied choice trace `τ` was rejected (wrong choice or invalid clock), **not** that `cmds` triggered undefined behavior.
4. **Confluence / non-interference is separate:** Choice-trace completeness does not imply that different choices produce equivalent states or commute across clients.

## Reconciliation hooks

When the **First Lean slice** lands, update this document at:
- **Section 1:** Link the landed relational transition definition and state whether it uses `Silmaril.Servers.State.Atomic`, `Silmaril.Semantics.Operational.WithUB`, or a local Redis relation with a bridge.
- **Section 3:** Replace the conceptual `Choice`, `stepVM`, and `runVM` blocks with actual Lean symbol names and record the exact soundness and existential completeness theorems and build commands.
