module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

/-- `autoID` agrees with `candidate … .auto`, which always succeeds. -/
theorem autoID_eq_candidate (now : UInt64) (last : ID) :
    candidate now last .auto = some (autoID now last) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoID_eq_candidate now last

/-- `autoID` always produces an ID strictly above `last`, whatever `now` reads.
This is the core soundness property: regardless of the input clock, the derived ID
is always a valid advancing ID, as long as the stream is below `ID.max`. -/
theorem autoID_advance (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    compare last (autoID now last) = .lt :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoID_advance now h

/-- The derived auto ID is never `0-0`, so the explicit-ID handler's zero check passes. -/
theorem autoID_nonzero (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    autoID now last ≠ ID.min :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoID_nonzero now h

/-- When the clock contributes (`last.ms < now`), the derived ID is `(now, 0)`.
This is the fresh-clock branch: the first sequence number under a new millisecond. -/
theorem autoID_clock (now : UInt64) (last : ID) (h : clockContributes now last) :
    autoID now last = ⟨now, 0⟩ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoID_clock now last h

/-- When the clock does not contribute (`now ≤ last.ms`), the derived ID is `ID.succ last`.
This is the compensation branch: the clock is behind, so the successor rule takes over.
The input time is fully irrelevant in this case. -/
theorem autoID_succ (now : UInt64) (last : ID) (h : ¬clockContributes now last) :
    autoID now last = ID.succ last :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoID_succ now last h

/-- `autoStep` is exactly `Generated.step` at the auto-ID form. -/
theorem autoStep_eq (now : UInt64) (store : Store) (key : Key) (fieldValue : Bytes × Bytes)
    (more : List (Bytes × Bytes)) (noMkstream : Bool) :
    autoStep now store key fieldValue more noMkstream =
      Generated.step now store (.xadd key .auto fieldValue more noMkstream) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.autoStep_eq now store key
    fieldValue more noMkstream

/-- When neither clock snapshot contributes (both ≤ `last.ms`), the auto step is
time-insensitive: different input times produce the same output. This is the
projection theorem for the clock-independent route. -/
theorem auto_time_insensitive_behind {now₁ now₂ : UInt64} {store : Store} {key : Key}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool}
    (h₁ : ¬clockContributes now₁ (lastGenerated store key))
    (h₂ : ¬clockContributes now₂ (lastGenerated store key)) :
    autoStep now₁ store key fieldValue more noMkstream =
      autoStep now₂ store key fieldValue more noMkstream :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.auto_time_insensitive_behind h₁ h₂

/-- The `<ms>-*` form is entirely time-independent: its result does not depend on `now`.
This lifts `Generated.step_milliseconds_time_independent` through the clocked replay layer. -/
theorem milliseconds_time_projection (now₁ now₂ : UInt64) (store : Store) (key : Key)
    (ms : UInt64) (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes))
    (noMkstream : Bool) :
    Generated.step now₁ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) =
      Generated.step now₂ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.milliseconds_time_projection
    now₁ now₂ store key ms fieldValue more noMkstream

/-! ## Trace replay theorems -/

/-- The schedule preserves the original trace as the second components. -/
theorem schedule_snd (trace : SnapshotTrace) : trace.schedule.map Prod.snd = trace :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.schedule_snd trace

/-- The executable replay satisfies its relational specification: the operations form a
legal sequential run of `timedStep` from the initial store, and their requests match
the trace in order. -/
theorem replayTrace_sound (store₀ : Store) (trace : SnapshotTrace) :
    TraceResult store₀ trace (replayTrace store₀ trace).1 (replayTrace store₀ trace).2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.replayTrace_sound store₀ trace

/-- The relational trace result holds for given responses and final store if and only if
they equal those of the executable `replayTrace`. Since `timedStep` is a total function,
the relational `Legal` characterization uniquely determines the responses and final
store given the trace.

This is the iff between the relational specification (`TraceResult`, using `State.Legal`
and `State.Atomic.ofFun`) and the executable replay. -/
theorem replayTrace_iff (store₀ : Store) (trace : SnapshotTrace)
    (resps : List Response) (store₁ : Store) :
    (∃ ops, TraceResult store₀ trace ops store₁ ∧
      ops.map Silmaril.Servers.State.Op.resp = resps) ↔
    replayResponses store₀ trace = resps ∧ (replayTrace store₀ trace).2 = store₁ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.replayTrace_iff
    store₀ trace resps store₁

/-! ## Time erasure theorems -/

/-- A clock-insensitive command produces the same step result regardless of its timestamp.
This is the per-step time-erasure projection: for `<ms>-*` and all explicit-ID stream
commands, the `commandTimeSnapshot()` value is irrelevant. -/
theorem clockInsensitive_step (store : Store) (tc : UInt64 × Generated.Command)
    (h : isClockInsensitive tc.2 = true) :
    Generated.timedStep store tc = Generated.timedStep store (eraseTime tc) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.clockInsensitive_step store tc h

/-- If every command in a trace is clock-insensitive, then erasing all timestamps
produces the same replay responses and the same final store. This lifts the per-step
`clockInsensitive_step` to full traces by induction. -/
theorem clockInsensitive_trace (store : Store) (trace : SnapshotTrace)
    (h : ∀ tc ∈ trace, isClockInsensitive tc.2 = true) :
    replayResponses store trace = replayResponses store (trace.map eraseTime) ∧
    (replayTrace store trace).2 = (replayTrace store (trace.map eraseTime)).2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.clockInsensitive_trace store trace h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
