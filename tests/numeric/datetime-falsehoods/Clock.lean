module

import Init

/-! Batch H of the Infinite Undo time falsehoods. See Clock.md for source pins,
model domains, and the distinction between synthetic and extracted inputs. -/

set_option autoImplicit false

namespace DatetimeFalsehoods.Clock

/-- One reference coordinate and one reading coordinate, in the same unit.
    Each witness specifies which instants it samples and which unit it uses. -/
abbrev Reading := Int → Int

def Within (bound observed expected : Int) : Prop :=
  -bound ≤ observed - expected ∧ observed - expected ≤ bound

def AgreeWithin (bound : Int) (actual reference : Reading) : Prop :=
  ∀ t, Within bound (actual t) (reference t)

def StableSkew (actual reference : Reading) : Prop :=
  ∀ a b, actual a - reference a = actual b - reference b

def ElapsedWithin (bound : Int) (actual reference : Reading) : Prop :=
  ∀ a b, a ≤ b → Within bound (actual b - actual a) (reference b - reference a)

def Nondecreasing (read : Reading) : Prop :=
  ∀ a b, a ≤ b → read a ≤ read b

def EmbedsOrder (read : Reading) : Prop :=
  ∀ a b, read a < read b ↔ a < b

def offset (delta : Int) : Reading := fun t => t + delta

theorem within_self {bound : Int} (h : 0 ≤ bound) (value : Int) :
    Within bound value value := by
  unfold Within
  omega

theorem agreeWithin_of_equal {bound : Int} (h : 0 ≤ bound) (read : Reading) :
    AgreeWithin bound read read :=
  fun t => within_self h (read t)

theorem within_same_display_offset (bound observed expected zone : Int) :
    Within bound (observed + zone) (expected + zone) ↔ Within bound observed expected := by
  unfold Within
  omega

-- F11, F14. Sample the reference and the two hosts at the same instant.
theorem one_second_error (t : Int) :
    offset 1 t - t = 1 ∧ ¬ Within 0 (offset 1 t) t := by
  unfold offset Within
  omega

theorem one_second_clock_disagrees : ¬ AgreeWithin 0 (offset 1) id :=
  fun h => (one_second_error 0).2 (h 0)

-- F12, F15. Use offset 0 for the reference or for the second host.
theorem offset_exceeds_bound (bound : Int) :
    ¬ AgreeWithin bound (offset (bound + 1)) id := by
  intro h
  have sample := (h 0).2
  simp [offset] at sample
  omega

/-- The same witness can be used on a bounded carrier if it has headroom. -/
theorem skew_exceeds_bound_in_range {lo hi bound now : Int}
    (hbound : 0 ≤ bound) (hlo : lo ≤ now) (hhi : now + (bound + 1) ≤ hi) :
    lo ≤ now ∧ now ≤ hi ∧ lo ≤ offset (bound + 1) now ∧
      offset (bound + 1) now ≤ hi ∧ ¬ Within bound (offset (bound + 1) now) now := by
  unfold offset Within
  omega

theorem in_range_skew_bound {lo hi a b : Int}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) : Within (hi - lo) a b := by
  unfold Within
  omega

-- F16, F19. POSIX.1-2024 §4.19 with all fields except tm_year zero.
-- The inputs used here are Gregorian January 1, 00:00:00 UTC in years ≥ 1970.
private def january1 (year : Int) : Int :=
  let y := year - 1900
  (y - 70) * 31536000 + ((y - 69) / 4 - (y - 1) / 100 + (y + 299) / 400) * 86400

def InSigned64Seconds (value : Int) : Prop :=
  -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807

theorem january1_samples :
    january1 1970 = 0 ∧ january1 2025 = 1735689600 ∧ january1 2100 = 4102444800 := by
  decide

/-- The two supported UTC reports differ by 55 displayed years and exceed any
    configured skew bound smaller than their nominal second difference. -/
theorem decades_of_skew (bound : Int) (h : bound < 1735689600) :
    InSigned64Seconds (january1 1970) ∧ InSigned64Seconds (january1 2025) ∧
      (2025 : Int) - 1970 = 55 ∧ ¬ Within bound (january1 1970) (january1 2025) := by
  refine ⟨by unfold InSigned64Seconds; decide, by unfold InSigned64Seconds; decide, by decide, ?_⟩
  rw [january1_samples.1, january1_samples.2.1]
  unfold Within
  omega

/-- At the 2025 reference instant, a one-day accuracy window rejects both
    a stale 1970 reading and a future 2100 reading, even on a signed 64-bit carrier. -/
theorem distant_wall_settings :
    InSigned64Seconds (january1 1970) ∧ InSigned64Seconds (january1 2100) ∧
      january1 1970 < january1 2025 ∧ january1 2025 < january1 2100 ∧
      ¬ Within 86400 (january1 1970) (january1 2025) ∧
      ¬ Within 86400 (january1 2100) (january1 2025) := by
  unfold InSigned64Seconds Within
  decide

-- F13, F17, F21–F23, M23. Constant origin offsets cancel from elapsed time.
theorem stableSkew_offsets (client server : Int) : StableSkew (offset client) (offset server) := by
  intro a b
  unfold offset
  omega

theorem elapsedWithin_offsets (client server bound : Int) (h : 0 ≤ bound) :
    ElapsedWithin bound (offset client) (offset server) := by
  intro a b _
  unfold offset Within
  omega

/-- At t = 0 the guest reads zero. It holds that tick until resume, then
    runs at unit rate in whole seconds. The sampled support starts at t = 0. -/
def pausedUntil (resume : Int) : Reading := fun t => max 0 (t - resume)

theorem paused_error_changes :
    pausedUntil 7200 1 - 1 = -1 ∧ pausedUntil 7200 2 - 2 = -2 ∧
      ¬ StableSkew (pausedUntil 7200) id := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have sample := h 1 2
  change (-1 : Int) = -2 at sample
  omega

/-- Synthetic server/client pair. The client gains one second every 30 seconds. -/
private def driftingClient : Reading := fun t => t + 1 + t / 30

theorem client_skew_changes :
    driftingClient 0 - 0 = 1 ∧ driftingClient 120 - 120 = 5 ∧
      ¬ StableSkew driftingClient id := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have sample := h 0 120
  change (1 : Int) = 5 at sample
  omega

def secondsPerMinute : Int := 60

/-- Every forward interval measuring the given number of ticks fits the elapsed cap. -/
def CompletesWithin (read : Reading) (ticks cap : Int) : Prop :=
  ∀ a b, a ≤ b → read b - read a = ticks → b - a ≤ cap

theorem ideal_minute_elapsed (origin cap : Int) (h : secondsPerMinute ≤ cap) :
    CompletesWithin (offset origin) secondsPerMinute cap := by
  intro a b _ ticks
  unfold offset at ticks
  omega

/-- Starting at zero, a 60-tick interval ends exactly one minute after resume. -/
theorem paused_minute_ends (resume t : Int) (h : 0 ≤ resume) :
    pausedUntil resume t - pausedUntil resume 0 = secondsPerMinute ↔
      t = resume + secondsPerMinute := by
  unfold pausedUntil secondsPerMinute
  omega

theorem paused_minute_elapsed_error (resume origin : Int) (h : 0 ≤ resume) :
    let finish := resume + secondsPerMinute
    (pausedUntil resume finish - pausedUntil resume 0) -
      (offset origin finish - offset origin 0) = -resume := by
  have ticks := (paused_minute_ends resume _ h).2 rfl
  dsimp only
  rw [ticks]
  unfold offset
  omega

theorem paused_minute_exceeds_tolerance (bound origin : Int) (h : 0 ≤ bound) :
    ¬ ElapsedWithin bound (pausedUntil (bound + 1)) (offset origin) := by
  have hstop : 0 ≤ bound + 1 := by omega
  let finish := bound + 1 + secondsPerMinute
  have ht : 0 ≤ finish := by unfold finish secondsPerMinute; omega
  intro close
  have sample := (close 0 finish ht).1
  have err := paused_minute_elapsed_error (bound + 1) origin hstop
  change (_ - _) - (_ - _) = -(bound + 1) at err
  rw [err] at sample
  omega

theorem two_hour_pause :
    (pausedUntil 7200 7260 - pausedUntil 7200 0 = secondsPerMinute) ∧
      (3600 : Int) < 7260 ∧ ¬ CompletesWithin (pausedUntil 7200) secondsPerMinute 3600 := by
  have ticks := (paused_minute_ends 7200 7260 (by decide)).2 (by decide)
  refine ⟨ticks, by decide, ?_⟩
  intro h
  have cap := h 0 7260 (by decide) ticks
  omega

/-- A set or offset cut adds a signed correction from cut onward. -/
def stepAt (read : Reading) (cut delta : Int) : Reading :=
  fun t => read t + if t < cut then 0 else delta

theorem elapsed_across_step {a b cut : Int} (origin delta : Int)
    (before : a < cut) (after : cut ≤ b) :
    stepAt (offset origin) cut delta b - stepAt (offset origin) cut delta a = (b - a) + delta := by
  simp [stepAt, offset, before, Int.not_lt.mpr after]
  omega

theorem elapsed_within_across_step {a b cut : Int} (origin delta bound : Int)
    (before : a < cut) (after : cut ≤ b) :
    Within bound (stepAt (offset origin) cut delta b - stepAt (offset origin) cut delta a)
      (b - a) ↔ -bound ≤ delta ∧ delta ≤ bound := by
  rw [elapsed_across_step origin delta before after]
  unfold Within
  omega

theorem step_exceeds_elapsed_tolerance (bound : Int) :
    ¬ ElapsedWithin bound (stepAt (offset 0) 101 (bound + 1)) id := by
  intro close
  have sample := close 100 101 (by decide)
  change Within bound (_ - _) (101 - 100) at sample
  have excess := ((elapsed_within_across_step 0 (bound + 1) bound
    (a := 100) (b := 101) (cut := 101) (by decide) (by decide)).mp sample).2
  omega

-- F27, F28. An application has a supplied time requirement on a replay window.
def SuppliesOn (read : Reading) (start stop target : Int) : Prop :=
  ∀ t, start ≤ t → t ≤ stop → read t = target

def fixed (target : Int) : Reading := fun _ => target

theorem fixed_supplies (start stop target : Int) : SuppliesOn (fixed target) start stop target :=
  fun _ _ _ => rfl

theorem historical_host_reading_inaccurate {host : Reading} {start stop target : Int}
    (window : start ≤ stop) (past : target < start)
    (supplies : SuppliesOn host start stop target) : ¬ AgreeWithin 0 host id := by
  intro accurate
  have first := supplies start (by omega) window
  have sample := (accurate start).1
  change -(0 : Int) ≤ host start - start at sample
  omega

theorem historical_replay_needs_other_reading {start stop target : Int}
    (window : start ≤ stop) (past : target < start) : ¬ SuppliesOn id start stop target :=
  fun supplies => historical_host_reading_inaccurate window past supplies
    (agreeWithin_of_equal (by decide) id)

theorem replay_fixture :
    SuppliesOn (fixed (january1 1970)) (january1 2025) (january1 2025 + 1) (january1 1970) ∧
      ¬ SuppliesOn id (january1 2025) (january1 2025 + 1) (january1 1970) :=
  ⟨fixed_supplies _ _ _, historical_replay_needs_other_reading (by
    rw [january1_samples.2.1]; decide) (by decide)⟩

theorem correcting_ahead_requires_drop {before next corrected : Int} (ahead : next < before)
    (accurate : Within 0 corrected next) : corrected < before := by
  unfold Within at accurate
  omega

private def correctedWall : Reading := stepAt (offset 2) 101 (-2)

theorem backward_correction :
    100 < (101 : Int) ∧ correctedWall 100 = 102 ∧
      Within 0 (correctedWall 101) 101 ∧ correctedWall 101 < correctedWall 100 := by
  have accurate : Within 0 (correctedWall 101) 101 := by unfold Within; decide
  exact ⟨by decide, by decide, accurate,
    correcting_ahead_requires_drop (by decide) accurate⟩

-- F32, M21, M33, M36, M76–M78. Identity, order, and grid are separate contracts.
def Identifies {Event : Type} (key : Event → Int) : Prop :=
  ∀ a b, key a = key b → a = b

theorem exact_reading_embeds_order : EmbedsOrder id :=
  fun _ _ => Iff.rfl

theorem exact_reading_identifies : Identifies (id : Reading) :=
  fun _ _ same => same

theorem embedsOrder_nondecreasing {read : Reading} (h : EmbedsOrder read) :
    Nondecreasing read := by
  intro a b ab
  exact Int.not_lt.mp fun ba => Int.not_lt.mpr ab ((h b a).1 ba)

theorem not_nondecreasing_of_drop {read : Reading} {a b : Int}
    (forward : a < b) (drop : read b < read a) : ¬ Nondecreasing read :=
  fun h => Int.not_lt.mpr (h a b (Int.le_of_lt forward)) drop

theorem not_embedsOrder_of_pair {read : Reading} {a b : Int}
    (forward : a < b) (flatOrDrop : read b ≤ read a) : ¬ EmbedsOrder read :=
  fun h => Int.not_lt.mpr flatOrDrop ((h a b).2 forward)

theorem event_keys_identify_when_times_unique {Event : Type} {occurrence : Event → Int}
    (uniqueTimes : Identifies occurrence) {encode : Reading} (ordered : EmbedsOrder encode) :
    Identifies (fun e => encode (occurrence e)) := by
  intro a b sameKey
  change encode (occurrence a) = encode (occurrence b) at sameKey
  rcases Int.lt_trichotomy (occurrence a) (occurrence b) with earlier | equal | later
  · have keys := (ordered _ _).2 earlier
    omega
  · exact uniqueTimes a b equal
  · have keys := (ordered _ _).2 later
    omega

/-- Boolean IDs stand for distinct events at t = 100. Any encoding of this
    instant on a common grid gives the same key. -/
theorem simultaneous_events_share_key (encode : Reading) :
    ¬ Identifies (fun (_ : Bool) => encode 100) :=
  fun h => Bool.noConfusion (h false true rfl)

/-- A grid-aligned, uncached sample of an ideal source in one integer unit. -/
def quantized (grid : Int) : Reading := fun t => t / grid * grid

theorem quantized_nondecreasing {grid : Int} (positive : 0 < grid) :
    Nondecreasing (quantized grid) :=
  fun _ _ earlier =>
    Int.mul_le_mul_of_nonneg_right (Int.ediv_le_ediv positive earlier) (Int.le_of_lt positive)

theorem quantized_error {grid : Int} (positive : 0 < grid) (t : Int) :
    0 ≤ t - quantized grid t ∧ t - quantized grid t < grid := by
  have quotient := Int.emod_add_ediv_mul t grid
  have lower := Int.emod_nonneg t (by omega : grid ≠ 0)
  have upper := Int.emod_lt_of_pos t positive
  unfold quantized
  omega

def OnGrid (grid : Int) (read : Reading) : Prop :=
  ∀ t, ∃ n, read t = n * grid

/-- Every grid point on the integer carrier is attainable as some reading. -/
def ExposesGrid (grid : Int) (read : Reading) : Prop :=
  ∀ n, ∃ t : Int, read t = n * grid

theorem exact_reading_exposes_grid (grid : Int) : ExposesGrid grid id :=
  fun n => ⟨n * grid, rfl⟩

theorem quantized_on_grid (grid : Int) : OnGrid grid (quantized grid) :=
  fun t => ⟨t / grid, rfl⟩

def nanosPerMillisecond : Int := 1000000

theorem millisecond_grid_omits_nanosecond :
    ¬ ExposesGrid 1 (quantized nanosPerMillisecond) := by
  rintro all
  obtain ⟨t, ht⟩ := all 1
  obtain ⟨n, hn⟩ := quantized_on_grid nanosPerMillisecond t
  have multiple : n * 1000000 = 1 := hn.symm.trans ht
  omega

theorem same_bin_same_reading {grid a b : Int} (sameBin : a / grid = b / grid) :
    quantized grid a = quantized grid b := by
  simp [quantized, sameBin]

theorem consecutive_calls_cross_tick :
    ¬ (quantized nanosPerMillisecond 999999 = quantized nanosPerMillisecond 1000000) := by
  decide

theorem consecutive_calls_tie :
    1 < (2 : Int) ∧ quantized nanosPerMillisecond 1 = 0 ∧
      quantized nanosPerMillisecond 1 = quantized nanosPerMillisecond 2 := by
  decide

theorem consecutive_calls_fail_to_identify :
    ¬ Identifies (quantized nanosPerMillisecond) :=
  fun h => (by decide : (1 : Int) ≠ 2) (h 1 2 consecutive_calls_tie.2.2)

theorem millisecond_samples_nondecreasing :
    Nondecreasing (quantized nanosPerMillisecond) :=
  quantized_nondecreasing (by decide)

theorem millisecond_samples_fail_to_embed_order :
    ¬ EmbedsOrder (quantized nanosPerMillisecond) :=
  not_embedsOrder_of_pair consecutive_calls_tie.1 (Int.le_of_eq consecutive_calls_tie.2.2.symm)

theorem backward_set_fails_nondecreasing : ¬ Nondecreasing correctedWall :=
  not_nondecreasing_of_drop backward_correction.1 backward_correction.2.2.2

theorem backward_set_fails_to_embed_order : ¬ EmbedsOrder correctedWall :=
  fun h => backward_set_fails_nondecreasing (embedsOrder_nondecreasing h)

-- M23. Nondecrease alone does not supply a rate contract.
theorem paused_reading_nondecreasing (resume : Int) : Nondecreasing (pausedUntil resume) := by
  intro a b earlier
  unfold pausedUntil
  omega

-- M36. IANA tzdata2025b: two whole-second inputs at the New York fall cut.
private def newYorkFold : Reading := stepAt (offset (-14400)) 1762063200 (-3600)

theorem new_york_fold_reverses_readings :
    newYorkFold 1762063199 = 1762048799 ∧ newYorkFold 1762063200 = 1762045200 ∧
      ¬ Nondecreasing newYorkFold := by
  exact ⟨by decide, by decide, not_nondecreasing_of_drop
    (a := 1762063199) (b := 1762063200) (by decide) (by decide)⟩

-- F33. Timestamp provenance selects which event instant to project.
structure RecordedEvent where
  occurred : Int
  recorded : Int
  transactionStart : Int

def RepresentsOccurrence (stamp : RecordedEvent → Int) : Prop :=
  ∀ event, stamp event = event.occurred

def stampAtOccurrence (read : Reading) (event : RecordedEvent) : Int :=
  read event.occurred

def stampAtRecording (read : Reading) (event : RecordedEvent) : Int :=
  read event.recorded

def stampAtTransactionStart (read : Reading) (event : RecordedEvent) : Int :=
  read event.transactionStart

theorem occurrence_stamp_with_accurate_clock {read : Reading} (accurate : AgreeWithin 0 read id) :
    RepresentsOccurrence (stampAtOccurrence read) := by
  intro event
  have sample := accurate event.occurred
  change Within 0 (read event.occurred) event.occurred at sample
  unfold Within at sample
  unfold stampAtOccurrence
  omega

theorem recording_and_transaction_stamps_differ_from_occurrence :
    ¬ RepresentsOccurrence (stampAtRecording id) ∧
      ¬ RepresentsOccurrence (stampAtTransactionStart id) :=
  ⟨fun h => (by decide : (105 : Int) ≠ 103) (h ⟨103, 105, 100⟩),
   fun h => (by decide : (100 : Int) ≠ 103) (h ⟨103, 105, 100⟩)⟩

-- M22. Exactly one tick per sample only yields a hit with joint rate and phase assumptions.
def FindsSample (read : Reading) (first period : Int) (last : Nat) (target : Int) : Prop :=
  ∃ n : Nat, n ≤ last ∧ read (first + period * (n : Int)) = target

theorem aligned_unit_sampling_finds {first target : Int} {last : Nat}
    (start : first ≤ target) (finish : target ≤ first + (last : Int)) :
    FindsSample id first 1 last target := by
  have index := Int.toNat_of_nonneg (show 0 ≤ target - first by omega)
  refine ⟨(target - first).toNat, ?_, ?_⟩
  · omega
  · change first + 1 * ((target - first).toNat : Int) = target
    omega

theorem forward_set_skips_target :
    (let read := stepAt (offset 0) 101 1
     read 100 = 101 - 1 ∧ read 101 = 101 + 1 ∧ ¬ FindsSample read 100 1 1 101) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨n, hn, seen⟩
  have cases : n = 0 ∨ n = 1 := by omega
  rcases cases with rfl | rfl
  · change (100 : Int) = 101 at seen
    omega
  · change (102 : Int) = 101 at seen
    omega

/-- One-second sampling on an exact nanosecond grid, with a 1 ns phase offset. -/
theorem off_grid_sampling_misses_exact_target :
    ¬ FindsSample id 1 1000000000 2 1000000000 := by
  rintro ⟨n, _, seen⟩
  change 1 + 1000000000 * (n : Int) = 1000000000 at seen
  omega

-- M28. One message, with a send → receive happens-before edge.
inductive PacketEvent where
  | send
  | receive

def SendBeforeReceive (a b : PacketEvent) : Prop := a = .send ∧ b = .receive

def PreservesCausality {Event : Type} (before : Event → Event → Prop) (stamp : Event → Int) : Prop :=
  ∀ a b, before a b → stamp a < stamp b

def exchangeStamps (sent received : Int) : PacketEvent → Int
  | .send => sent
  | .receive => received

theorem integer_timestamp_keys_total (a b : Int) : a ≤ b ∨ b ≤ a := Int.le_total a b

theorem exchange_preserves_causality_iff (sent received : Int) :
    PreservesCausality SendBeforeReceive (exchangeStamps sent received) ↔ sent < received := by
  constructor
  · exact fun h => h .send .receive ⟨rfl, rfl⟩
  · rintro h _ _ ⟨rfl, rfl⟩
    exact h

theorem lamport_receive_preserves_causality (sent receiver : Int) :
    PreservesCausality SendBeforeReceive (exchangeStamps sent (max sent receiver + 1)) := by
  apply (exchange_preserves_causality_iff _ _).2
  omega

theorem skewed_exchange_reverses_causality :
    (100 : Int) < 101 ∧ offset 0 101 < offset 2 100 ∧
      ¬ PreservesCausality SendBeforeReceive (exchangeStamps (offset 2 100) (offset 0 101)) := by
  rw [exchange_preserves_causality_iff]
  decide

-- M30–M31. Relative sleep on a reference millisecond line.
inductive Wake where
  | timer
  | interrupted
  deriving DecidableEq

structure SleepTrace where
  start : Nat
  requested : Nat
  runnable : Nat
  returned : Nat
  wake : Wake

def SleepTrace.Valid (s : SleepTrace) : Prop :=
  s.start ≤ s.runnable ∧ s.runnable ≤ s.returned ∧
    (s.wake = .timer → s.start + s.requested ≤ s.runnable)

def SleepTrace.Exact (s : SleepTrace) : Prop := s.returned - s.start = s.requested

def SleepTrace.AtLeastRequested (s : SleepTrace) : Prop := s.requested ≤ s.returned - s.start

theorem on_deadline_without_dispatch_delay (s : SleepTrace)
    (deadline : s.runnable = s.start + s.requested) (immediate : s.returned = s.runnable) :
    s.Exact := by
  unfold SleepTrace.Exact
  omega

theorem timer_completion_at_least_requested (s : SleepTrace) (valid : s.Valid)
    (timer : s.wake = .timer) : s.AtLeastRequested := by
  have deadline := valid.2.2 timer
  have dispatch := valid.2.1
  unfold SleepTrace.AtLeastRequested
  omega

private def delayedSleep : SleepTrace := ⟨0, 1000, 1000, 1020, .timer⟩
private def interruptedSleep : SleepTrace := ⟨0, 1000, 100, 100, .interrupted⟩

theorem sleep_dispatch_delay_exceeds_request :
    delayedSleep.Valid ∧ delayedSleep.returned - delayedSleep.start = 1020 ∧ ¬ delayedSleep.Exact := by
  unfold SleepTrace.Valid SleepTrace.Exact
  decide

theorem interrupted_sleep_finishes_early :
    interruptedSleep.Valid ∧ interruptedSleep.returned - interruptedSleep.start = 100 ∧
      ¬ interruptedSleep.AtLeastRequested := by
  unfold SleepTrace.Valid SleepTrace.AtLeastRequested
  decide

end DatetimeFalsehoods.Clock
