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

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
