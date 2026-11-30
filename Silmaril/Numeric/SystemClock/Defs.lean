module

public import Silmaril.Numeric.UnixRepresentation.Defs
public import Silmaril.Numeric.UnixInterop.Defs
public import Silmaril.Numeric.UnixProfiles.Integration.Defs

/-! Logical observations of Unix clock calls. The environment supplies readings and
reported resolutions. The call profiles select sources and determine the observable
return value and output fields. -/

@[expose] public section

namespace Silmaril.Numeric.SystemClock

open Timestamp UnixRepresentation

inductive SecondsWidth where
  | signed32 | signed64
  deriving DecidableEq, Repr

def SecondsWidth.format : SecondsWidth → WordFormat
  | .signed32 => .int32
  | .signed64 => .int64

/-- The unit is supplied at each use of the underlying word codec. -/
abbrev SecondsWidth.Word (width : SecondsWidth) := width.format.Payload

/-- Signed seconds and a normalized fractional field, in units of 1/base seconds. -/
structure SplitTime (width : SecondsWidth) (base : Nat) where
  seconds : width.Word
  fraction : Fin base

abbrev TimespecFields (width : SecondsWidth) := SplitTime width 1000000000
abbrev TimevalFields (width : SecondsWidth) := SplitTime width 1000000

/-- A logical 64-bit seconds field plus a normalized fraction that fits in 32 bits. -/
abbrev Logical96 := TimespecFields .signed64

def SplitTime.secondsCount {width : SecondsWidth} {base : Nat} (fields : SplitTime width base) :
    Int := width.format.toInt fields.seconds

def TimespecFields.nanoseconds {width : SecondsWidth} (fields : TimespecFields width) : Int :=
  fields.secondsCount * 1000000000 + fields.fraction.val

def TimevalFields.nanoseconds {width : SecondsWidth} (fields : TimevalFields width) : Int :=
  fields.secondsCount * 1000000000 + (fields.fraction.val : Int) * 1000

/-- Split nanoseconds using the shared Euclidean timespec and check the seconds field. -/
def splitNanoseconds (width : SecondsWidth) (nanos : Int) :
    Except ConversionError (TimespecFields width) :=
  let value := Timespec.ofTicks (⟨nanos⟩ : Ticks .utcInstant .nanosecond)
  if h : width.format.InRange value.seconds then
    .ok ⟨width.format.ofInt value.seconds h, value.nanoseconds⟩
  else .error .outOfRange

/-- Take the microsecond projection of a normalized nanosecond pair. -/
def TimespecFields.toTimeval {width : SecondsWidth} (fields : TimespecFields width) :
    TimevalFields width :=
  ⟨fields.seconds, ⟨fields.fraction.val / 1000, by have := fields.fraction.isLt; omega⟩⟩

def Logical96.fractionWord (value : Logical96) : UInt32 :=
  UInt32.ofNatLT value.fraction.val (by
    have := value.fraction.isLt
    change value.fraction.val < 4294967296
    omega)

def Logical96.ofWords? (seconds : Int64) (fraction : UInt32) : Option Logical96 :=
  if h : fraction.toNat < 1000000000 then some ⟨seconds, ⟨fraction.toNat, h⟩⟩ else none

inductive WallRead where
  | precise | coarse
  deriving DecidableEq, Repr

inductive ElapsedRead where
  | monotonic | raw | coarse | boottime
  deriving DecidableEq, Repr

/-- Keys denote individual clock instances. Host, domain, process and thread keys
    must distinguish lifetimes and clock namespaces wherever applicable. -/
inductive Source where
  | wall (host : Nat) (mode : WallRead)
  | elapsed (host domain : Nat) (mode : ElapsedRead)
  | processCPU (host process : Nat)
  | threadCPU (host thread : Nat)
  deriving DecidableEq, Repr

structure Context where
  host : Nat
  elapsedDomain : Nat
  process : Nat
  thread : Nat

structure Reading where
  source : Source
  nanoseconds : Int
  deriving DecidableEq, Repr

/-- Only realtime readings have a Unix-epoch interpretation. -/
def Reading.unixTicks? (reading : Reading) : Option (Ticks .utcInstant .nanosecond) :=
  match reading.source with
  | .wall .. => some ⟨reading.nanoseconds⟩
  | _ => none

/-- Subtract samples only with a shared source and reference point. -/
def Reading.delta? (start finish : Reading) : Option Int :=
  if start.source = finish.source then some (finish.nanoseconds - start.nanoseconds) else none

abbrev Resolution := { nanos : Int // 0 < nanos }

/-- A possible external accuracy contract, in nanoseconds and on the same axis. -/
def Reading.Within (reading : Reading) (reference bound : Int) : Prop :=
  |reading.nanoseconds - reference| ≤ bound

structure Snapshot where
  read : Source → Int
  resolution : Source → Resolution

def Snapshot.sample (state : Snapshot) (source : Source) : Reading :=
  ⟨source, state.read source⟩

/-- An environmental transition for the stable monotonic POSIX source. Realtime
    samples may step. CPU time semantics are selected by the implementation. -/
def Snapshot.PosixFollows (before after : Snapshot) : Prop :=
  ∀ host domain, before.read (.elapsed host domain .monotonic) ≤
    after.read (.elapsed host domain .monotonic)

/-- An environmental transition for covered Linux clocks, using the same
    boot/namespace and task lifetimes on both sides. -/
def Snapshot.LinuxFollows (before after : Snapshot) : Prop :=
  ∀ source : Source, match source with
    | .wall .. => True
    | _ => before.read source ≤ after.read source


/-- Floor to a positive grid. This can model a coarsener when one is specified. -/
def Resolution.floor (resolution : Resolution) (nanos : Int) : Int :=
  nanos / resolution.val * resolution.val

/-- Feed a supported physical wall convention into the observation model on the exact grid. -/
noncomputable def wallSample? (host : Nat) (clock : UnixClock.Convention) (t : clock.domain) :
    Option Reading :=
  (UnixInterop.exactNanoseconds? (clock.forward t)).map fun ticks =>
    ⟨.wall host .precise, ticks.ticks⟩

/-- The existing Linux step convention is one possible physical input to a realtime read. -/
noncomputable def linuxWallSample? (host : Nat) (schedule : UnixClock.Schedule)
    (domain : Set ℝ) (t : domain) : Option Reading :=
  wallSample? host (UnixProfiles.Integration.linuxOn schedule domain) t

inductive Errno where
  | einval | efault | eoverflow
  deriving DecidableEq, Repr

/-- Failure describes the return and errno, without specifying memory after a fault. -/
inductive Call (α : Type) where
  | success (output : α)
  | failure (errno : Errno)
  | outsideProfile
  deriving Repr

/-- C status for the three int-returning calls. A successful call does not report an errno. -/
def Call.status? {α : Type} : Call α → Option Int
  | .success _ => some 0
  | .failure _ => some (-1)
  | .outsideProfile => none

def Call.output? {α : Type} : Call α → Option α
  | .success output => some output
  | _ => none

def Call.errno? {α : Type} : Call α → Option Errno
  | .failure errno => some errno
  | _ => none

inductive Destination where
  | writable | null | fault
  deriving DecidableEq

/-- Logical return and optional output on success. -/
structure TimeResult (width : SecondsWidth) where
  returned : width.Word
  stored : Option width.Word

def TimeResult.make {width : SecondsWidth} (value : width.Word) (store : Bool) : TimeResult width :=
  ⟨value, if store then some value else none⟩

/-- A successful time call can have the bit pattern of the error sentinel. -/
def timeReturn? {width : SecondsWidth} : Call (TimeResult width) → Option Int
  | .success result => some (width.format.toInt result.returned)
  | .failure _ => some (-1)
  | .outsideProfile => none

inductive Selection where
  | known (source : Source)
  | invalid
  | outsideProfile
  deriving DecidableEq, Repr

namespace Internal

def fieldsOrOutside (nanos : Int) : Call (TimespecFields .signed64) :=
  match splitNanoseconds .signed64 nanos with
  | .ok fields => .success fields
  | .error _ => .outsideProfile

def syscallClockTime (state : Snapshot) (selection : Selection)
    (dest : Destination) : Call (TimespecFields .signed64) :=
  match selection, dest with
  | .outsideProfile, _ => .outsideProfile
  | .invalid, _ => .failure .einval
  | .known source, .writable => fieldsOrOutside (state.read source)
  | .known _, _ => .failure .efault

def syscallClockRes (state : Snapshot) (selection : Selection)
    (dest : Destination) : Call (Option (TimespecFields .signed64)) :=
  match selection, dest with
  | .outsideProfile, _ => .outsideProfile
  | .invalid, _ => .failure .einval
  | .known _, .null => .success none
  | .known _, .fault => .failure .efault
  | .known source, .writable =>
    match fieldsOrOutside (state.resolution source).val with
    | .success fields => .success (some fields)
    | _ => .outsideProfile

end Internal

open Internal

namespace Posix2024

inductive ClockId where
  | realtime | monotonic | processCPU | threadCPU | unknown
  deriving DecidableEq

structure CpuOptions where
  process : Bool
  thread : Bool

def select (context : Context) (cpu : CpuOptions) : ClockId → Selection
  | .realtime => .known (.wall context.host .precise)
  | .monotonic => .known (.elapsed context.host context.elapsedDomain .monotonic)
  | .processCPU => if cpu.process then .known (.processCPU context.host context.process)
      else .invalid
  | .threadCPU => if cpu.thread then .known (.threadCPU context.host context.thread)
      else .invalid
  | .unknown => .invalid

/-- Issue 8 specifies downward truncation between nonnegative grid multiples.
    This profile retains a supplied negative reading as-is. -/
def observedNanoseconds (state : Snapshot) (source : Source) : Int :=
  let nanos := state.read source
  if 0 ≤ nanos then (state.resolution source).floor nanos else nanos

/-- Issue 8 with signed 64-bit time_t and writable tp. -/
def clockGettime (state : Snapshot) (context : Context) (cpu : CpuOptions) (id : ClockId) :
    Call (TimespecFields .signed64) :=
  match select context cpu id with
  | .known source =>
    match splitNanoseconds .signed64 (observedNanoseconds state source) with
    | .ok fields => .success fields
    | .error _ => .failure .eoverflow
  | _ => .failure .einval

/-- A null res suppresses the write and still validates the clock ID. -/
def clockGetres (state : Snapshot) (context : Context) (cpu : CpuOptions) (id : ClockId)
    (store : Bool) : Call (Option (TimespecFields .signed64)) :=
  syscallClockRes state (select context cpu id) (if store then .writable else .null)

/-- Issue 8 seconds observation in a signed 64-bit profile that reports overflow. -/
def time (reading : Ticks .utcInstant .second) (store : Bool) : Call (TimeResult .signed64) :=
  match WordFormat.int64.encode reading .second with
  | .ok word => .success (TimeResult.make word store)
  | .error _ => .failure .eoverflow

end Posix2024

namespace Posix2018

/-- Issue 7 XSI gettimeofday with a writable tp and null tzp.
    The caller supplies an already sampled microsecond reading. -/
def gettimeofday (width : SecondsWidth) (reading : Ticks .utcInstant .microsecond) :
    Call (TimevalFields width) :=
  match splitNanoseconds width reading.denote.ticks with
  | .ok fields => .success fields.toTimeval
  | .error _ => .outsideProfile

end Posix2018

namespace Linux612

/-- Static clock IDs in the Linux v6.12 profile. Dynamic IDs, alarm clocks and
    TAI remain outside this call model. -/
def select (context : Context) (id : Int32) : Selection :=
  match id.toInt with
  | 0 => .known (.wall context.host .precise)
  | 1 => .known (.elapsed context.host context.elapsedDomain .monotonic)
  | 2 => .known (.processCPU context.host context.process)
  | 3 => .known (.threadCPU context.host context.thread)
  | 4 => .known (.elapsed context.host context.elapsedDomain .raw)
  | 5 => .known (.wall context.host .coarse)
  | 6 => .known (.elapsed context.host context.elapsedDomain .coarse)
  | 7 => .known (.elapsed context.host context.elapsedDomain .boottime)
  | 8 | 9 | 11 => .outsideProfile
  | n => if n < 0 then .outsideProfile else .invalid

/-- x86-64 LP64 syscall path. Fresh and cached clocks have independent samples. -/
def clockGettime (state : Snapshot) (context : Context) (id : Int32) (dest : Destination) :
    Call (TimespecFields .signed64) :=
  syscallClockTime state (select context id) dest

/-- Kernel timer configuration. The tick length is LOW_RES_NSEC, and
    high-resolution timer mode changes hrtimer_resolution to one nanosecond. -/
structure Configuration where
  tick : Resolution
  highResolutionTimers : Bool

def Configuration.resolution (config : Configuration) : Source → Resolution
  | .processCPU .. | .threadCPU .. => ⟨1, by decide⟩
  | .wall _ .coarse | .elapsed _ _ .coarse => config.tick
  | _ => if config.highResolutionTimers then ⟨1, by decide⟩ else config.tick

/-- x86-64 LP64 syscall path. Resolution is an interval determined by the selected clock. -/
def clockGetres (config : Configuration) (context : Context) (id : Int32) (dest : Destination) :
    Call (Option (TimespecFields .signed64)) :=
  syscallClockRes ⟨fun _ => 0, config.resolution⟩ (select context id) dest

/-- x86-64 LP64 syscall path with null tz. The vDSO uses the same projection
    for a writable tv and similarly allows a null tv. -/
def gettimeofday (state : Snapshot) (host : Nat) (dest : Destination) :
    Call (Option (TimevalFields .signed64)) :=
  match dest with
  | .null => .success none
  | .fault => .failure .efault
  | .writable =>
    match fieldsOrOutside (state.read (.wall host .precise)) with
    | .success fields => .success (some fields.toTimeval)
    | _ => .outsideProfile

/-- x86-64 LP64 syscall time takes seconds from the cached realtime sample. -/
def time (state : Snapshot) (host : Nat) (dest : Destination) : Call (TimeResult .signed64) :=
  match dest with
  | .fault => .failure .efault
  | .null | .writable =>
    match fieldsOrOutside (state.read (.wall host .coarse)) with
    | .success fields => .success (TimeResult.make fields.seconds (decide (dest = .writable)))
    | _ => .outsideProfile

/-- glibc 2.40 x86-64 LP64 can bind time to the vDSO. That path reads the
    cached realtime base seconds. The store flag describes a writable or null pointer. -/
def vdsoTime (cachedRealtimeSeconds : Int64) (store : Bool) : Call (TimeResult .signed64) :=
  .success (TimeResult.make cachedRealtimeSeconds store)

/-- x86-64 Linux errno numbers, including those glibc sets for syscall errors. -/
def errnoNumber : Errno → Int
  | .einval => 22
  | .efault => 14
  | .eoverflow => 75

end Linux612

namespace FreeBSD142

/-- FreeBSD 14.2 kernel selectors for the wall and uptime-backed clock family. -/
def select (context : Context) (id : Int32) : Selection :=
  match id.toInt with
  | 0 | 9 => .known (.wall context.host .precise)
  | 10 => .known (.wall context.host .coarse)
  | 4 | 5 | 7 | 11 => .known (.elapsed context.host context.elapsedDomain .monotonic)
  | 8 | 12 => .known (.elapsed context.host context.elapsedDomain .coarse)
  | 1 | 2 | 13 | 14 | 15 => .outsideProfile
  | n => if n < 0 then .outsideProfile else .invalid

def clockGettime (state : Snapshot) (context : Context) (id : Int32) (dest : Destination) :
    Call (TimespecFields .signed64) :=
  syscallClockTime state (select context id) dest

/-- These selectors all report the same timecounter-derived resolution.
    FreeBSD's syscall handles a null destination before validating the ID. -/
def clockGetres (context : Context) (timecounterHz : {hz : Nat // 1 < hz}) (id : Int32)
    (dest : Destination) : Call (Option (TimespecFields .signed64)) :=
  let resolution : Resolution := ⟨(1000000000 / timecounterHz.val + 1 : Nat), Int.natCast_pos.mpr (Nat.succ_pos _)⟩
  if dest = .null then .success none
  else syscallClockRes ⟨fun _ => 0, fun _ => resolution⟩ (select context id) dest

end FreeBSD142

end Silmaril.Numeric.SystemClock
