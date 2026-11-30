module

public import Silmaril.Numeric.SystemClock.Defs
import Silmaril.Proofs.Numeric.SystemClock.Laws

public section

namespace Silmaril.Numeric.SystemClock

open Timestamp

theorem split_eq_ok_iff {width : SecondsWidth} {nanos : Int} {fields : TimespecFields width} :
    splitNanoseconds width nanos = .ok fields ↔ fields.nanoseconds = nanos :=
  Proofs.Numeric.SystemClock.split_eq_ok_iff

theorem split_eq_overflow_iff (width : SecondsWidth) (nanos : Int) :
    splitNanoseconds width nanos = .error .outOfRange ↔
      nanos < width.format.min * 1000000000 ∨ (width.format.max + 1) * 1000000000 ≤ nanos :=
  Proofs.Numeric.SystemClock.split_eq_overflow_iff width nanos

theorem timeval_floor_error {width : SecondsWidth} (fields : TimespecFields width) :
    0 ≤ fields.nanoseconds - fields.toTimeval.nanoseconds ∧
      fields.nanoseconds - fields.toTimeval.nanoseconds < 1000 :=
  Proofs.Numeric.SystemClock.timeval_floor_error fields

theorem logical96_roundtrip (fields : Logical96) :
    Logical96.ofWords? fields.seconds fields.fractionWord = some fields :=
  Proofs.Numeric.SystemClock.logical96_roundtrip fields

theorem resolution_floor_bounds (resolution : Resolution) (nanos : Int) :
    0 ≤ nanos - resolution.floor nanos ∧ nanos - resolution.floor nanos < resolution.val :=
  Proofs.Numeric.SystemClock.resolution_floor_bounds resolution nanos

theorem equal_resolution_without_accuracy (source : Source) (resolution : Resolution)
    (bound : Int) :
    ∃ accurate inaccurate : Snapshot,
      accurate.resolution source = resolution ∧ inaccurate.resolution source = resolution ∧
      (accurate.sample source).Within 0 |bound| ∧ ¬ (inaccurate.sample source).Within 0 |bound| :=
  Proofs.Numeric.SystemClock.equal_resolution_without_accuracy source resolution bound

theorem wallSample_eq_some_iff (host : Nat) (clock : UnixClock.Convention) (t : clock.domain)
    (ticks : Ticks .utcInstant .nanosecond) :
    wallSample? host clock t = some ⟨.wall host .precise, ticks.ticks⟩ ↔
      UnixClock.unixSeconds ticks = clock.forward t :=
  Proofs.Numeric.SystemClock.wallSample_eq_some_iff host clock t ticks

theorem linux_gettime_eq_success_iff {state : Snapshot} {context : Context} {id : Int32}
    {fields : TimespecFields .signed64} :
    Linux612.clockGettime state context id .writable = .success fields ↔
      ∃ source, Linux612.select context id = .known source ∧ fields.nanoseconds = state.read source :=
  Proofs.Numeric.SystemClock.linux_gettime_eq_success_iff

theorem linux_getres_eq_success_iff {config : Linux612.Configuration} {context : Context} {id : Int32}
    {fields : TimespecFields .signed64} :
    Linux612.clockGetres config context id .writable = .success (some fields) ↔
      ∃ source, Linux612.select context id = .known source ∧
        fields.nanoseconds = (config.resolution source).val :=
  Proofs.Numeric.SystemClock.linux_getres_eq_success_iff

/-- Chronological samples on the same Linux elapsed clock preserve its ordering. -/
theorem linux_elapsed_nondecreasing {before after : Snapshot} (ordered : before.LinuxFollows after)
    {context : Context} {id : Int32} {host domain : Nat} {mode : ElapsedRead}
    (selected : Linux612.select context id = .known (.elapsed host domain mode))
    {a b : TimespecFields .signed64}
    (ha : Linux612.clockGettime before context id .writable = .success a)
    (hb : Linux612.clockGettime after context id .writable = .success b) :
    a.nanoseconds ≤ b.nanoseconds :=
  Proofs.Numeric.SystemClock.linux_elapsed_nondecreasing ordered selected ha hb

theorem linux_gettimeofday_projection {state : Snapshot} {context : Context}
    {fields : TimespecFields .signed64}
    (h : Linux612.clockGettime state context 0 .writable = .success fields) :
    Linux612.gettimeofday state context.host .writable = .success (some fields.toTimeval) :=
  Proofs.Numeric.SystemClock.linux_gettimeofday_projection h

theorem linux_time_projection {state : Snapshot} {context : Context} {fields : TimespecFields .signed64}
    (h : Linux612.clockGettime state context 5 .writable = .success fields) (store : Bool) :
    Linux612.time state context.host (if store then .writable else .null) =
      .success (TimeResult.make fields.seconds store) :=
  Proofs.Numeric.SystemClock.linux_time_projection h store

theorem posix_monotonic {before after : Snapshot} (chronological : before.PosixFollows after)
    {context : Context} {cpu : Posix2024.CpuOptions}
    (stable : before.resolution (.elapsed context.host context.elapsedDomain .monotonic) =
      after.resolution (.elapsed context.host context.elapsedDomain .monotonic))
    {a b : TimespecFields .signed64}
    (ha : Posix2024.clockGettime before context cpu .monotonic = .success a)
    (hb : Posix2024.clockGettime after context cpu .monotonic = .success b) :
    a.nanoseconds ≤ b.nanoseconds :=
  Proofs.Numeric.SystemClock.posix_monotonic chronological stable ha hb

theorem Reading.delta_eq_none_of_ne {start finish : Reading} (h : start.source ≠ finish.source) :
    start.delta? finish = none := by simp [delta?, h]

theorem freebsd_realtime_precise (context : Context) :
    FreeBSD142.select context 9 = FreeBSD142.select context 0 := rfl

theorem freebsd_monotonic_precise (context : Context) :
    FreeBSD142.select context 11 = FreeBSD142.select context 4 := rfl

end Silmaril.Numeric.SystemClock
