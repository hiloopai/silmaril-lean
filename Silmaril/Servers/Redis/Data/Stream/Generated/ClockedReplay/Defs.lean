module

public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs

/-!
# Clocked replay for standalone bare-* XADD

This module defines the atomic observed replay interface for `XADD key * field value …`
with an explicit command-time input. The time `now : UInt64` represents the value of
Redis's `commandTimeSnapshot()` at the moment the XADD handler runs.

## Time input

The time is a plain `UInt64` millisecond value, supplied as an explicit argument to
each step — not a hidden global, not encoded in a schedule or choice. It is
**not constrained**: the model handles any time value, including one that is behind
the stream's last generated ID. This matches Redis's behavior: backward clocks are
ordinary inputs, compensated by the successor rule.

## Monotonicity

Sampled times need **not** be monotonic. The model's `auto_advance` theorem (in
`Data.Stream.Generated.Thms`) proves that `*` always derives a valid advancing ID
regardless of `now`, as long as the stream is below `ID.max`. Stream entry IDs *are*
monotonically increasing, but that monotonicity is a consequence of the candidate
derivation and compare check, not a constraint on the input clock.

## Distinction from the expiry clock

The `Millis` type in `ClockedSession` and `ClockedStore` represents the server-wide
logical snapshot for key expiry. It uses a nondecreasing advance model (see
`ClockedSession.runStep`, which rejects backward advances) and a lookup/active
cutoff. The XADD command-time snapshot is a **separate** clock:

- It is read once per command (or shared across slots in a clean EXEC batch)
- It has **no monotonicity requirement** in the stream model
- It affects only the generated ID, not key visibility or deadlines
- Its numeric range is `UInt64` (the full 64-bit milliseconds component), not `Millis`

The two clocks can be sampled at different times in Redis: `commandTimeSnapshot()`
runs in `call()` before the handler; expiry lazy-delete runs inside each handler's
lookup. The model keeps them separate.

## EXEC time-sharing seam

In Redis 8.12.0, `commandTimeSnapshot()` is called in `enterExecutionUnit` (src/server.c
~line 860). The execution nesting counter `server.execution_nesting` guards the snapshot:
only the transition from nesting 0→1 takes a new snapshot. Inside EXEC, the outer
`call()` takes the snapshot at nesting 0→1; each inner `call()` for queued commands
transitions 1→2, so the nesting-zero check is false and **no new snapshot is taken**.
All queued commands therefore share EXEC's snapshot.

This module does not implement EXEC batching. The clocked replay here is for standalone
(non-batched) commands, each with its own explicit time. The EXEC time-sharing seam
is recorded for future tranches.

Sources (pinned at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `commandTimeSnapshot()` (src/server.c ~line 198)
* `enterExecutionUnit` (src/server.c ~line 860): nesting guard for snapshot
* `call()` snapshot point (src/server.c ~lines 5124–5137)
* EXEC handler (src/multi.c lines 185–257): iterates queued commands
* `streamNextID` (src/t_stream.c lines 349–358): handles `*`, calls `commandTimeSnapshot()`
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

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
