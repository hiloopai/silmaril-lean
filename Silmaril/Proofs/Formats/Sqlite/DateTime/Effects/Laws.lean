module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Defs
import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.DateTime.Effects

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Effects
open Silmaril.Formats.Sqlite.DateTime.Effects.Interaction

theorem direct_range_time_t (jd : IJD) (h : directRange jd = true) :
    0 ≤ localtimeSecond jd ∧ localtimeSecond jd ≤ 2147385600 := by
  obtain ⟨lo, hi⟩ : 210866760000000 ≤ jd ∧ jd ≤ 213014145600000 := of_decide_eq_true h
  have hnonneg : 0 ≤ jd := Int.le_trans (by decide) lo
  have lower := Int.ediv_le_ediv (c := 1000) (by decide) lo
  have upper := Int.ediv_le_ediv (c := 1000) (by decide) hi
  simp only [localtimeSecond, unixEpoch, Int.tdiv_eq_ediv_of_nonneg hnonneg]
  change 0 ≤ jd / 1000 - 210866760000 ∧ jd / 1000 - 210866760000 ≤ 2147385600
  exact ⟨Int.sub_nonneg_of_le lower, Int.sub_le_sub_right upper _⟩

theorem direct_range_unix_iff (ticks : Int) :
    directRange (unixEpoch + ticks) = true ↔ 0 ≤ ticks ∧ ticks ≤ 2147385600000 := by
  change decide (210866760000000 ≤ 210866760000000 + ticks ∧
    210866760000000 + ticks ≤ 213014145600000) = true ↔ _
  simp only [decide_eq_true_eq]
  omega

theorem localtime_second_unix (ticks : Int) (h : 0 ≤ ticks) :
    localtimeSecond (unixEpoch + ticks) = ticks / 1000 := by
  have nonneg : 0 ≤ unixEpoch + ticks := Int.add_nonneg (by decide) h
  rw [localtimeSecond, Int.tdiv_eq_ediv_of_nonneg nonneg]
  change (210866760000 * 1000 + ticks) / 1000 - 210866760000 = ticks / 1000
  rw [Int.mul_add_ediv_right _ _ (by decide), Int.add_comm 210866760000, Int.add_sub_cancel]

theorem equivalent_year_bounds (year : Int) :
    1997 ≤ equivalentYear year ∧ equivalentYear year ≤ 2003 := by
  have upper := Int.tmod_lt_of_pos year (b := 4) (by decide)
  have lower := Int.lt_tmod_of_pos year (b := 4) (by decide)
  unfold equivalentYear
  omega

theorem zone_omitted (profile : LocaltimeProfile) (h : profile.build = .omitted)
    (purity : Purity) (name : String) (modifier : ZoneModifier) (state : DateState) :
    zoneStep profile purity name modifier state = .done .reject := by
  simp [zoneStep, h, Pure.pure]

theorem zone_denied (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (purity : Purity) (name : String) (err : SqlError) (denied : purity.check name = some err)
    (modifier : ZoneModifier) (state : DateState) :
    zoneStep profile purity name modifier state = .done (.error err) := by
  simp [zoneStep, enabled, denied, Pure.pure]

theorem utc_noop (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (name : String) (state : DateState) (h : state.isUtc = true) :
    zoneStep profile .ordinary name .utc state = .done (.next state) := by
  simp [zoneStep, enabled, Purity.check, h, Pure.pure]

theorem localtime_noop (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (name : String) (state : DateState) (h : state.isLocal = true) :
    zoneStep profile .ordinary name .localtime state = .done (.next { state with isUtc := false }) := by
  simp [zoneStep, enabled, Purity.check, h, Pure.pure]

theorem clock_cached (vfs : VfsClock) (cache : ClockCache) (h : cache.reading ≠ 0) :
    readClock vfs .statement cache = .done (cache.reading, cache) := by
  simp [readClock, h, Pure.pure]

theorem clock_first_int64 (vfs : VfsClock) (h : vfs.usesInt64 = true) :
    readClock vfs .statement .beginStep = .ask .currentTimeInt64 (fun
      | .ok value => .done (value.toInt, ⟨value.toInt⟩)
      | .error .. => .done (0, .beginStep)) := by
  simp only [readClock, ClockCache.beginStep, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    sampleClock, h, Bind.bind, Interaction.bind, Pure.pure]
  congr
  funext reply
  cases reply <;> rfl

theorem clock_first_legacy (vfs : VfsClock) (h : vfs.usesInt64 = false) :
    readClock vfs .statement .beginStep = .ask .currentTime (fun
      | .ok day => .done (legacyMilliseconds day, ⟨legacyMilliseconds day⟩)
      | .error .. => .done (0, .beginStep)) := by
  simp only [readClock, ClockCache.beginStep, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    sampleClock, h, Bind.bind, Interaction.bind, Pure.pure]
  congr
  funext reply
  cases reply <;> rfl

theorem clock_negative_reject (vfs : VfsClock) (cache : ClockCache) (h : cache.reading < 0)
    (name : String) (state : DateState) :
    setCurrent .ordinary name vfs .statement cache state = .done (.reject, cache) := by
  have ne : cache.reading ≠ 0 := Int.ne_of_lt h
  have le : cache.reading ≤ 0 := Int.le_of_lt h
  simp [setCurrent, Purity.check, clock_cached vfs cache ne, Bind.bind, Interaction.bind,
    Pure.pure, le]

theorem localtime_input_direct (state : DateState) (jd : IJD) (h : state.iJD = some jd)
    (direct : directRange jd = true) :
    localtimeInput state = ⟨localtimeSecond jd, 0⟩ := by
  simp [localtimeInput, Internal.sourceIJD, h, direct]

private theorem osLocaltime_bound (profile : LocaltimeProfile) (second : Int)
    (weight : Request → Nat)
    (native : ∀ entry, weight (.localtime entry second) ≤ 1)
    (alternate : profile.build = .staticBuffer →
      weight (.localtime (.alternate profile.threadsafe) second) = 0) :
    Bounded weight 1 (osLocaltime profile second) := by
  obtain ⟨build, threadsafe, untestable, fault⟩ := profile
  cases build <;> cases untestable <;> cases fault <;>
    simp [osLocaltime, LocaltimeProfile.effectiveFault, Interaction.call, Bind.bind,
      Interaction.bind, Pure.pure, Bounded, native, alternate]

private theorem toLocaltime_bound (profile : LocaltimeProfile) (state : DateState)
    {weight : Request → Nat} {budget : Nat}
    (h : ∀ second, Bounded weight budget (osLocaltime profile second)) :
    Bounded weight budget (toLocaltime profile state) := by
  unfold toLocaltime
  apply bounded_bind (left := budget) (right := 0) (h _)
  intro reply
  cases reply <;> trivial

private theorem utcSearch_bounded (profile : LocaltimeProfile) (original guess : IJD)
    (remaining : Nat) {weight : Request → Nat} {perProbe : Nat}
    (h : ∀ second, Bounded weight perProbe (osLocaltime profile second)) :
    Bounded weight ((remaining + 1) * perProbe) (utcSearch profile original remaining guess) := by
  induction remaining generalizing guess with
  | zero =>
    rw [utcSearch, Nat.zero_add, Nat.one_mul]
    apply bounded_bind (left := perProbe) (right := 0) (toLocaltime_bound profile _ h)
    intro reply
    cases reply with
    | error => trivial
    | ok localState =>
      dsimp only
      split <;> trivial
  | succ remaining ih =>
    rw [utcSearch, Nat.succ_mul, Nat.add_comm]
    apply bounded_bind (toLocaltime_bound profile _ h)
    intro reply
    cases reply with
    | error => trivial
    | ok localState =>
      dsimp only
      split
      · trivial
      · exact ih _

theorem utcSearch_bound (profile : LocaltimeProfile) (original guess : IJD) (remaining : Nat) :
    Bounded (localtimeProbeWeight profile) (remaining + 1)
      (utcSearch profile original remaining guess) := by
  rw [← Nat.mul_one (remaining + 1)]
  apply utcSearch_bounded
  intro second
  apply osLocaltime_bound
  · intro entry
    cases entry <;> simp [localtimeProbeWeight]
    split <;> decide
  · intro h
    simp [localtimeProbeWeight, h]

private theorem osLocaltime_call_bound (profile : LocaltimeProfile) (second : Int) :
    Bounded (fun _ => 1) 2 (osLocaltime profile second) := by
  obtain ⟨build, threadsafe, untestable, fault⟩ := profile
  cases build <;> cases untestable <;> cases fault <;>
    simp [osLocaltime, LocaltimeProfile.effectiveFault, Interaction.call, Bind.bind,
      Interaction.bind, Pure.pure, Bounded]

theorem utc_trace_calls {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original : IJD) {before after : σ} {trace : List Event} {result : Except SqlError IJD}
    (h : Runs allows (utcSearch profile original 3 original) before trace result after) :
    trace.length ≤ 8 := by
  have b := utcSearch_bounded profile original original 3 (osLocaltime_call_bound profile)
  have count (events : List Event) : (events.map fun _ => (1 : Nat)).sum = events.length := by
    induction events with
    | nil => rfl
    | cons _ _ ih => simp [ih, Nat.add_comm]
  rw [← count trace]
  exact trace_weight h b

theorem utcSearch_failure {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before after : σ} {trace : List Event} {err : SqlError}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.error err) after) :
    Runs allows (utcSearch profile original remaining guess) before trace (.error err) after := by
  rw [utcSearch]
  refine List.append_nil trace ▸ bind_runs h ?_
  exact .done _ _

theorem utcSearch_last {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) {before after : σ} {trace : List Event} {localState : DateState}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.ok localState) after) :
    Runs allows (utcSearch profile original 0 guess) before trace (.ok guess) after := by
  rw [utcSearch]
  refine List.append_nil trace ▸ bind_runs h ?_
  dsimp only
  split <;> exact .done _ _

theorem utcSearch_converged {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before after : σ} {trace : List Event}
    {localState : DateState}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.ok localState) after)
    (fixed : Internal.sourceIJD (Internal.computeJD localState) = original) :
    Runs allows (utcSearch profile original remaining guess) before trace (.ok guess) after := by
  rw [utcSearch]
  refine List.append_nil trace ▸ bind_runs h ?_
  simpa [fixed, Pure.pure] using (Runs.done (.ok guess : Except SqlError IJD) after :
    Runs allows (.done (.ok guess : Except SqlError IJD)) after [] (.ok guess) after)

theorem utcSearch_retry {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before mid after : σ}
    {left right : List Event} {localState : DateState} {result : Except SqlError IJD}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before left (.ok localState) mid)
    (different : Internal.sourceIJD (Internal.computeJD localState) ≠ original)
    (rest : Runs allows (utcSearch profile original remaining
      (guess - (Internal.sourceIJD (Internal.computeJD localState) - original)))
      mid right result after) :
    Runs allows (utcSearch profile original (remaining + 1) guess) before (left ++ right)
      result after := by
  rw [utcSearch]
  refine bind_runs h ?_
  simpa [Int.sub_eq_zero, different] using rest

theorem utcSearch_constant_offset {σ : Type} {allows : Allows σ}
    (profile : LocaltimeProfile) (original offset : IJD) (remaining : Nat)
    {before mid after : σ} {left right : List Event} {first second : DateState}
    (nonzero : offset ≠ 0)
    (firstRun : Runs allows (toLocaltime profile {iJD := some original}) before left (.ok first) mid)
    (firstValue : Internal.sourceIJD (Internal.computeJD first) = original + offset)
    (secondRun : Runs allows (toLocaltime profile {iJD := some (original - offset)})
      mid right (.ok second) after)
    (secondValue : Internal.sourceIJD (Internal.computeJD second) = original - offset + offset) :
    Runs allows (utcSearch profile original (remaining + 1) original) before (left ++ right)
      (.ok (original - offset)) after := by
  have correction : Internal.sourceIJD (Internal.computeJD first) - original = offset := by
    rw [firstValue, Int.add_comm original, Int.add_sub_cancel]
  have different : Internal.sourceIJD (Internal.computeJD first) ≠ original := by
    intro eq
    apply nonzero
    rw [← correction, eq, Int.sub_self]
  apply utcSearch_retry profile original original remaining firstRun different
  rw [correction]
  exact utcSearch_converged profile original (original - offset) remaining secondRun
    (secondValue.trans (Int.sub_add_cancel original offset))

theorem utc_trace_probes {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original : IJD) {before after : σ} {trace : List Event} {result : Except SqlError IJD}
    (h : Runs allows (utcSearch profile original 3 original) before trace result after) :
    (trace.map fun event => localtimeProbeWeight profile event.request).sum ≤ 4 :=
  trace_weight h (utcSearch_bound profile original original 3)

end Silmaril.Proofs.Formats.Sqlite.DateTime.Effects
