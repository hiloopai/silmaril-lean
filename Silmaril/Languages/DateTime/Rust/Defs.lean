module

public import Silmaril.Languages.DateTime.Defs

/-! Rust std 1.85.0, x86_64-unknown-linux-gnu. -/

@[expose] public section

namespace Silmaril.Languages.DateTime.Rust

open Numeric.Timestamp Numeric.UnixRepresentation

/-- `std::time::Duration` stores unsigned seconds and normalized nanoseconds. -/
structure Duration where
  seconds : UInt64
  subsecNanos : Fin 1000000000
  deriving DecidableEq, Repr

def Duration.asNanos (value : Duration) : Nat :=
  value.seconds.toNat * 1000000000 + value.subsecNanos.val

/-- Check the carry in `Duration::new`. In Rust the unchecked API panics on overflow. -/
def Duration.new? (seconds : UInt64) (nanos : UInt32) : Option Duration :=
  let remainder := nanos.toNat % 1000000000
  let total := seconds.toNat + nanos.toNat / 1000000000
  if h : total < UInt64.size then
    some ⟨UInt64.ofNatLT total h, ⟨remainder, Nat.mod_lt _ (by decide)⟩⟩
  else none

def Duration.ofNanos? (nanos : Nat) : Option Duration :=
  let seconds := nanos / 1000000000
  if h : seconds < UInt64.size then
    some ⟨UInt64.ofNatLT seconds h, ⟨nanos % 1000000000, Nat.mod_lt _ (by decide)⟩⟩
  else none

def Duration.checkedAdd (left right : Duration) : Option Duration :=
  ofNanos? (left.asNanos + right.asNanos)

/-- The suffix selected by plain `Duration` Debug. The default decimal describes the
    exact duration in this unit, omitting trailing fractional zeros. -/
def Duration.debugUnit (value : Duration) : TickUnit :=
  if value.seconds ≠ 0 then .second
  else if 1000000 ≤ value.subsecNanos.val then .millisecond
  else if 1000 ≤ value.subsecNanos.val then .microsecond
  else .nanosecond

/-- The Unix implementation's `SystemTime` representation. -/
structure SystemTime where
  seconds : Int64
  subsecNanos : Fin 1000000000
  deriving DecidableEq, Repr

def SystemTime.unixEpoch : SystemTime := ⟨0, 0⟩

def SystemTime.toTicks (value : SystemTime) : UnixNanos :=
  (⟨value.seconds.toInt, value.subsecNanos⟩ : Timespec .utcInstant).toTicks

/-- Adapter for the timespec interval, including times before the epoch. -/
def SystemTime.ofTicks? (value : UnixNanos) : Option SystemTime :=
  let split := Timespec.ofTicks value
  if h : WordFormat.int64.InRange split.seconds then
    some ⟨WordFormat.int64.ofInt split.seconds h, split.nanoseconds⟩
  else none

def SystemTime.checkedAdd (value : SystemTime) (delta : Duration) : Option SystemTime :=
  ofTicks? ⟨value.toTicks.ticks + delta.asNanos⟩

def SystemTime.checkedSub (value : SystemTime) (delta : Duration) : Option SystemTime :=
  ofTicks? ⟨value.toTicks.ticks - delta.asNanos⟩

/-- Denotation of the absolute duration inside `Ok` or `SystemTimeError`, in ns. -/
def SystemTime.durationSince (later earlier : SystemTime) : Except Nat Nat :=
  let delta := later.toTicks.ticks - earlier.toTicks.ticks
  if delta < 0 then .error delta.natAbs else .ok delta.toNat

abbrev Instant (origin : ClockOrigin) := Sample .rustInstant origin

def Instant.checkedDurationSince {origin : ClockOrigin} (later earlier : Instant origin) :
    Option Duration :=
  let delta := later.difference earlier
  if delta < 0 then none else Duration.ofNanos? delta.toNat

/-- Observable outcome of the infallible API for valid Unix `Instant` samples. -/
def Instant.durationSince {origin : ClockOrigin} (later earlier : Instant origin) : Duration :=
  (later.checkedDurationSince earlier).getD ⟨0, 0⟩

/-- Linux std's Debug representation exposes the two native fields. Debug's textual spelling
    is outside this contract. Instant Debug does not serialize an epoch timestamp. -/
def SystemTime.debugFields (value : SystemTime) : Int64 × Fin 1000000000 :=
  (value.seconds, value.subsecNanos)

end Silmaril.Languages.DateTime.Rust
