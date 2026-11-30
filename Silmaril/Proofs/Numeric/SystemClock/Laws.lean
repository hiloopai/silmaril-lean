module

public import Silmaril.Numeric.SystemClock.Defs
import Silmaril.Numeric.UnixRepresentation.Thms
import Silmaril.Numeric.UnixInterop.Thms

public section

namespace Silmaril.Proofs.Numeric.SystemClock

open Silmaril.Numeric
open _root_.Silmaril.Numeric.SystemClock _root_.Silmaril.Numeric.SystemClock.Internal
open Timestamp _root_.Silmaril.Numeric.UnixRepresentation

theorem split_eq_ok_iff {width : SecondsWidth} {nanos : Int} {fields : TimespecFields width} :
    splitNanoseconds width nanos = .ok fields ↔ fields.nanoseconds = nanos := by
  let input : Ticks .utcInstant .nanosecond := ⟨nanos⟩
  let value := Timespec.ofTicks input
  change (if h : width.format.InRange value.seconds then
    Except.ok ⟨width.format.ofInt value.seconds h, value.nanoseconds⟩ else
      Except.error ConversionError.outOfRange) = Except.ok fields ↔ fields.nanoseconds = nanos
  constructor
  · intro h
    split at h
    next fits =>
      cases h
      have recovery := congrArg Ticks.ticks (Timespec.toTicks_ofTicks input)
      simpa [TimespecFields.nanoseconds, SplitTime.secondsCount, value, Timespec.toTicks,
        input, Ticks.denote, TickUnit.nanosecondsPerTick] using recovery
    next => cases h
  · intro h
    let original : Timespec .utcInstant := ⟨fields.secondsCount, fields.fraction⟩
    have heq : original.toTicks = input := congrArg Ticks.mk h
    have hv : value = original := by
      change Timespec.ofTicks input = original
      rw [← heq, Timespec.ofTicks_toTicks]
    have fits : width.format.InRange original.seconds := WordFormat.toInt_inRange fields.seconds
    rw [hv, dite_eq_left fits]
    congr 1
    cases width with
    | signed32 =>
      cases fields with
      | mk word fraction =>
        exact congrArg (fun sec : Int32 => (⟨sec, fraction⟩ : TimespecFields .signed32))
          (Int32.ofIntLE_toInt word)
    | signed64 =>
      cases fields with
      | mk word fraction =>
        exact congrArg (fun sec : Int64 => (⟨sec, fraction⟩ : TimespecFields .signed64))
          (Int64.ofIntLE_toInt word)

theorem split_eq_overflow_iff (width : SecondsWidth) (nanos : Int) :
    splitNanoseconds width nanos = .error .outOfRange ↔
      nanos < width.format.min * 1000000000 ∨ (width.format.max + 1) * 1000000000 ≤ nanos := by
  simp only [splitNanoseconds, Timespec.ofTicks, Ticks.denote, TickUnit.nanosecondsPerTick,
    Int.mul_one]
  split
  next fits =>
    change width.format.min ≤ nanos / 1000000000 ∧ nanos / 1000000000 ≤ width.format.max at fits
    simp only [reduceCtorEq, false_iff]
    omega
  next overflow =>
    change ¬ (width.format.min ≤ nanos / 1000000000 ∧
      nanos / 1000000000 ≤ width.format.max) at overflow
    simp only [true_iff]
    omega

theorem timeval_floor_error {width : SecondsWidth} (fields : TimespecFields width) :
    0 ≤ fields.nanoseconds - fields.toTimeval.nanoseconds ∧
      fields.nanoseconds - fields.toTimeval.nanoseconds < 1000 := by
  simp only [TimespecFields.nanoseconds, TimevalFields.nanoseconds, TimespecFields.toTimeval,
    SplitTime.secondsCount]
  omega

theorem logical96_roundtrip (fields : Logical96) :
    Logical96.ofWords? fields.seconds fields.fractionWord = some fields := by
  cases fields
  simp [Logical96.ofWords?, Logical96.fractionWord, UInt32.toNat_ofNatLT]

theorem resolution_floor_bounds (resolution : Resolution) (nanos : Int) :
    0 ≤ nanos - resolution.floor nanos ∧ nanos - resolution.floor nanos < resolution.val := by
  have eq := Int.emod_add_ediv_mul nanos resolution.val
  have lo := Int.emod_nonneg nanos (ne_of_gt resolution.property)
  have hi := Int.emod_lt_of_pos nanos resolution.property
  rw [Resolution.floor]
  omega

theorem equal_resolution_without_accuracy (source : Source) (resolution : Resolution)
    (bound : Int) :
    ∃ accurate inaccurate : Snapshot,
      accurate.resolution source = resolution ∧ inaccurate.resolution source = resolution ∧
      (accurate.sample source).Within 0 |bound| ∧ ¬ (inaccurate.sample source).Within 0 |bound| := by
  refine ⟨⟨fun _ => 0, fun _ => resolution⟩, ⟨fun _ => |bound| + 1, fun _ => resolution⟩,
    rfl, rfl, ?_, ?_⟩
  · simp [Reading.Within, Snapshot.sample]
  · have nonneg : 0 ≤ |bound| + 1 := by have := abs_nonneg bound; omega
    simp [Reading.Within, Snapshot.sample, abs_of_nonneg nonneg]

theorem wallSample_eq_some_iff (host : Nat) (clock : UnixClock.Convention) (t : clock.domain)
    (ticks : Ticks .utcInstant .nanosecond) :
    wallSample? host clock t = some ⟨.wall host .precise, ticks.ticks⟩ ↔
      UnixClock.unixSeconds ticks = clock.forward t := by
  rw [← UnixInterop.exactNanoseconds_eq_some_iff]
  unfold wallSample?
  cases UnixInterop.exactNanoseconds? (clock.forward t) with
  | none => simp
  | some n => cases n; cases ticks; simp

theorem linux_gettime_eq_success_iff {state : Snapshot} {context : Context} {id : Int32}
    {fields : TimespecFields .signed64} :
    Linux612.clockGettime state context id .writable = .success fields ↔
      ∃ source, Linux612.select context id = .known source ∧ fields.nanoseconds = state.read source := by
  unfold Linux612.clockGettime syscallClockTime
  cases h : Linux612.select context id with
  | invalid => simp
  | outsideProfile => simp
  | known source =>
    simp only [Selection.known.injEq, exists_eq_left', fieldsOrOutside]
    cases hs : splitNanoseconds .signed64 (state.read source) <;>
      simp_all [← split_eq_ok_iff]

theorem linux_getres_eq_success_iff {config : Linux612.Configuration} {context : Context} {id : Int32}
    {fields : TimespecFields .signed64} :
    Linux612.clockGetres config context id .writable = .success (some fields) ↔
      ∃ source, Linux612.select context id = .known source ∧
        fields.nanoseconds = (config.resolution source).val := by
  unfold Linux612.clockGetres syscallClockRes
  cases hs : Linux612.select context id with
  | invalid => simp
  | outsideProfile => simp
  | known source =>
    simp only [Selection.known.injEq, exists_eq_left', fieldsOrOutside]
    cases h : splitNanoseconds .signed64 (config.resolution source).val <;>
      simp_all [← split_eq_ok_iff]

theorem linux_gettimeofday_projection {state : Snapshot} {context : Context}
    {fields : TimespecFields .signed64}
    (h : Linux612.clockGettime state context 0 .writable = .success fields) :
    Linux612.gettimeofday state context.host .writable = .success (some fields.toTimeval) := by
  change fieldsOrOutside (state.read (.wall context.host .precise)) = .success fields at h
  simp [Linux612.gettimeofday, h]

theorem linux_time_projection {state : Snapshot} {context : Context} {fields : TimespecFields .signed64}
    (h : Linux612.clockGettime state context 5 .writable = .success fields) (store : Bool) :
    Linux612.time state context.host (if store then .writable else .null) =
      .success (TimeResult.make fields.seconds store) := by
  change fieldsOrOutside (state.read (.wall context.host .coarse)) = .success fields at h
  cases store <;> simp [Linux612.time, h]

theorem posix_monotonic {before after : Snapshot} (chronological : before.PosixFollows after)
    {context : Context} {cpu : Posix2024.CpuOptions}
    (stable : before.resolution (.elapsed context.host context.elapsedDomain .monotonic) =
      after.resolution (.elapsed context.host context.elapsedDomain .monotonic))
    {a b : TimespecFields .signed64}
    (ha : Posix2024.clockGettime before context cpu .monotonic = .success a)
    (hb : Posix2024.clockGettime after context cpu .monotonic = .success b) :
    a.nanoseconds ≤ b.nanoseconds := by
  let source := Source.elapsed context.host context.elapsedDomain .monotonic
  have success {state : Snapshot} {fields : TimespecFields .signed64}
      (h : Posix2024.clockGettime state context cpu .monotonic = .success fields) :
      fields.nanoseconds = Posix2024.observedNanoseconds state source := by
    unfold Posix2024.clockGettime at h
    change (match splitNanoseconds .signed64 (Posix2024.observedNanoseconds state source) with
      | .ok x => Call.success x
      | .error _ => .failure .eoverflow) = .success fields at h
    split at h
    · rename_i observed eq
      cases h
      exact split_eq_ok_iff.mp eq
    · cases h
  rw [success ha, success hb]
  have hm := chronological context.host context.elapsedDomain
  change before.read source ≤ after.read source at hm
  change before.resolution source = after.resolution source at stable
  unfold Posix2024.observedNanoseconds
  by_cases h : 0 ≤ before.read source
  · rw [ite_eq_left h, ite_eq_left (h.trans hm), stable]
    exact Int.mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (after.resolution source).property hm)
      (after.resolution source).property.le
  · by_cases h' : 0 ≤ after.read source
    · rw [ite_eq_right h, ite_eq_left h']
      exact (Int.lt_of_not_ge h).le.trans (Int.mul_nonneg
        (Int.ediv_nonneg h' (after.resolution source).property.le)
        (after.resolution source).property.le)
    · simpa only [ite_eq_right h, ite_eq_right h'] using hm

/-- Chronological samples on the same Linux elapsed clock preserve its ordering. -/
theorem linux_elapsed_nondecreasing {before after : Snapshot} (ordered : before.LinuxFollows after)
    {context : Context} {id : Int32} {host domain : Nat} {mode : ElapsedRead}
    (selected : Linux612.select context id = .known (.elapsed host domain mode))
    {a b : TimespecFields .signed64}
    (ha : Linux612.clockGettime before context id .writable = .success a)
    (hb : Linux612.clockGettime after context id .writable = .success b) :
    a.nanoseconds ≤ b.nanoseconds := by
  obtain ⟨sa, hsa, ea⟩ := linux_gettime_eq_success_iff.mp ha
  obtain ⟨sb, hsb, eb⟩ := linux_gettime_eq_success_iff.mp hb
  cases hsa.symm.trans selected
  cases hsb.symm.trans selected
  rw [ea, eb]
  exact ordered (.elapsed host domain mode)

end Silmaril.Proofs.Numeric.SystemClock
