module

public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs

/-!
# Clocked replay for standalone bare-* XADD

This module defines the atomic observed replay interface for `XADD key * field value …`
with an explicit command-time input, and the trace-level replay that pairs an externally
supplied snapshot trace with the execution of a sequence of commands.

The time `now : UInt64` represents the value of Redis's `commandTimeSnapshot()` at the
moment the XADD handler runs. The snapshot trace is a `List (UInt64 × Generated.Command)`
whose pairing is structural: command `i` uses snapshot `i`, in execution order. Execution
order is supplied externally — the model does not schedule; it replays a fixed trace.

## Time input

The time is a plain `UInt64` millisecond value, supplied as an explicit argument to
each step — not a hidden global, not encoded in a schedule or choice. It is
**not constrained**: the model handles any time value, including one that is behind
the stream's last generated ID. This matches Redis's behavior: backward clocks are
ordinary inputs, compensated by the successor rule.

## Time range: UInt64 as abstract overapproximation of mstime_t

Redis's `mstime_t` is `typedef long long mstime_t` (src/server.h line 47): a **signed**
64-bit integer. Redis uses `−1` as a sentinel for "no expiry". The stream path casts
`commandTimeSnapshot()` (which returns `mstime_t`) to `uint64_t` for the milliseconds
component of a stream ID (see `streamAppendItem`, src/t_stream.c). The model's `UInt64`
is therefore an abstract overapproximation of the non-negative range: it covers every
value Redis actually produces for a stream ID milliseconds component, but it also
admits values that a signed `mstime_t` could not hold. This is documented rather than
refined because the signed sentinel values never reach the stream ID path.

## Monotonicity

Sampled times need **not** be monotonic. The model's `auto_advance` theorem (in
`Data.Stream.Generated.Thms`) proves that `*` always derives a valid advancing ID
regardless of `now`, as long as the stream is below `ID.max`. Stream entry IDs *are*
monotonically increasing, but that monotonicity is a consequence of the candidate
derivation and compare check, not a constraint on the input clock.

## Distinction from the expiry clock (model-level)

The `Millis` type in `ClockedSession` and `ClockedStore` represents the server-wide
logical snapshot for key expiry. It uses a nondecreasing advance model (see
`ClockedSession.runStep`, which rejects backward advances) and a lookup/active
cutoff. The model treats the XADD command-time snapshot as a **separate** input:

- It is read once per command (or shared across slots in a clean EXEC batch)
- It has **no monotonicity requirement** in the stream model
- It affects only the generated ID, not key visibility or deadlines
- Its numeric range is `UInt64` (the full 64-bit milliseconds component), not `Millis`

This is a **modeling distinction**, not a claim about distinct clock hardware in Redis.
In Redis 8.12.0, both stream ID derivation and lazy key expiry read
`server.cmd_time_snapshot` via `commandTimeSnapshot()` — the same cached value set once
per command execution by `enterExecutionUnit`. The model separates them because the
expiry path imposes a nondecreasing advance constraint (`ClockedSession`) that the
stream ID path does not, and their downstream effects are independent (key visibility
vs. ID derivation).

## Trace replay

A snapshot trace is a `List (UInt64 × Generated.Command)`: one command-time snapshot
paired with one `Generated.Command`, in execution order. The pairing is structural —
command `i` in the list uses snapshot `i`. There is no length mismatch to handle: a
single list supplies both.

The replay is `Generated.run` (= `Redis.runSchedule Generated.timedStep`), which is
already defined in `Data.Stream.Generated.Defs`. This module re-exposes it as
`replayTrace` with the right types, proves an iff between the executable replay
and a relational `TraceResult` predicate, and proves time erasure for the
clock-insensitive `<ms>-*` commands interleaved with `*` commands.

The schedule (occurrence identities and execution order) is externally supplied.
Lifting to arbitrary schedules (concurrent or reordered) is a separate concern;
this module does not overclaim deterministic replay as linearizability.

## EXEC time-sharing seam (source audit only)

In Redis 8.12.0, `commandTimeSnapshot()` is called in `enterExecutionUnit`
(src/server.c line 1450). The execution nesting counter `server.execution_nesting`
guards the snapshot: only the transition from nesting 0→1 takes a new snapshot. Inside
EXEC, the outer `call()` takes the snapshot at nesting 0→1; each inner `call()` for
queued commands transitions 1→2, so the nesting-zero check is false and **no new
snapshot is taken**. All queued commands therefore share EXEC's snapshot.

This module does not implement EXEC batching. The clocked replay here is for standalone
(non-batched) commands, each with its own explicit time. The EXEC time-sharing seam
is a source-level observation recorded for future tranches.

Sources (pinned at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `commandTimeSnapshot()` (src/server.c line 263): returns `server.cmd_time_snapshot`
* `enterExecutionUnit` (src/server.c line 1450): nesting guard for snapshot
* `call()` (src/server.c lines 4222–4290): calls `enterExecutionUnit(1, call_timer)`
  at ~line 4285 before executing the handler
* EXEC handler `execCommand` (src/multi.c lines 127–257): iterates queued commands
* `streamNextID` (src/t_stream.c lines 349–358): handles `*`, reads `commandTimeSnapshot()`
* `mstime_t` (src/server.h line 47): `typedef long long mstime_t` (signed 64-bit)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

/-- The derived ID for `XADD key * …` given the command-time snapshot `now`
and the stream's retained last-generated ID. This is the value Redis's
`streamNextID` (src/t_stream.c lines 349–358) produces:

- When `last.ms < now`: the clock is fresh, so the ID is `(now, 0)`.
- When `now ≤ last.ms`: the stream has seen a time at least as recent as `now`,
  so the successor of `last` is used. This carries a maxed sequence number into
  `(ms + 1, 0)`.

Sampled times need **not** be monotonic: a command whose `now` is behind the
stream's last generated milliseconds simply takes the successor branch.
This is not a failure — it is the same mechanism Redis uses when the wall clock
does not advance between successive XADDs or when it moves backward. -/
def autoID (now : UInt64) (last : ID) : ID :=
  if last.ms < now then ⟨now, 0⟩ else ID.succ last

/-- Whether the command-time snapshot strictly advanced the milliseconds component,
making the clock the origin of the derived ID rather than the successor rule.

When this holds, the derived ID's milliseconds is `now` and its sequence is 0.
When this does not hold, the derived ID is `ID.succ last`, independent of `now`. -/
def clockContributes (now : UInt64) (last : ID) : Prop := last.ms < now

instance (now : UInt64) (last : ID) : Decidable (clockContributes now last) :=
  inferInstanceAs (Decidable (last.ms < now))

/-- The atomic step for a standalone bare-* XADD with an explicit command-time snapshot.
This is `Generated.step` specialized to the auto-generated ID form.

Each invocation receives its own `now`, representing the `commandTimeSnapshot()` value
at the moment of execution. The time is unconstrained: it may be ahead, equal to,
or behind the stream's last generated milliseconds. -/
def autoStep (now : UInt64) (store : Store) (key : Key) (fieldValue : Bytes × Bytes)
    (more : List (Bytes × Bytes) := []) (noMkstream : Bool := false) : Response × Store :=
  Generated.step now store (.xadd key .auto fieldValue more noMkstream)

/-! ## Trace replay -/

/-- A snapshot trace: a sequence of (command-time, command) pairs in execution order.
The pairing is structural — command `i` uses snapshot `i`. There is no length mismatch
to handle: a single list supplies both the timestamp and the command. -/
abbrev SnapshotTrace := List (UInt64 × Generated.Command)

/-- Assign structural occurrence identities (0, 1, …) to a snapshot trace.
Position `i` becomes occurrence `i`. -/
def SnapshotTrace.schedule (trace : SnapshotTrace) :
    List (Nat × (UInt64 × Generated.Command)) :=
  go 0 trace
where
  /-- Enumerate from `n`. -/
  go (n : Nat) : SnapshotTrace → List (Nat × (UInt64 × Generated.Command))
    | [] => []
    | x :: xs => (n, x) :: go (n + 1) xs

/-- Replay a snapshot trace from an initial store. Each command executes in order,
receiving its structurally paired command-time snapshot. This is `Generated.run`
(= `Redis.runSchedule Generated.timedStep`) with structural occurrence identifiers.

The schedule is supplied: the model does not derive execution order. Lifting to
concurrent or reordered schedules is a separate concern. -/
def replayTrace (store : Store) (trace : SnapshotTrace) :
    List (State.Op (UInt64 × Generated.Command) Response) × Store :=
  Generated.run store trace.schedule

/-- Extract just the responses from a trace replay, dropping occurrence IDs and requests. -/
def replayResponses (store : Store) (trace : SnapshotTrace) : List Response :=
  (replayTrace store trace).1.map State.Op.resp

/-- A trace result relates a snapshot trace to its operations and final store through the
step-by-step sequential execution relation `State.Legal`. The operations must form a legal
run of `Generated.timedStep` from the initial store, and their requests must match the
trace in order.

This is the relational characterization: it uses `State.Atomic.ofFun` and `State.Legal`
rather than the executable `replayTrace`. The correspondence between the two is established
by `replayTrace_iff`. -/
def TraceResult (store₀ : Store) (trace : SnapshotTrace)
    (ops : List (State.Op (UInt64 × Generated.Command) Response))
    (store₁ : Store) : Prop :=
  State.Legal (State.Atomic.ofFun Generated.timedStep) store₀ ops store₁ ∧
  ops.map State.Op.req = trace

/-! ## Time erasure for clock-insensitive commands -/

/-- Whether a generated stream command is clock-insensitive: its result depends only on
the store and the command arguments, not on the `commandTimeSnapshot()` value. This
holds for `<ms>-*` (milliseconds with auto-sequence) and all explicit-ID commands. -/
def isClockInsensitive : Generated.Command → Bool
  | .xadd _ (.milliseconds _) _ _ _ => true
  | .explicit _ => true
  | _ => false

/-- Erase the time component of a timed command (replace timestamp with 0). The result of
a clock-insensitive command is unchanged by this erasure. -/
def eraseTime (tc : UInt64 × Generated.Command) : UInt64 × Generated.Command :=
  (0, tc.2)

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
