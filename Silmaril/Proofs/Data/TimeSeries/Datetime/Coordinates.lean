module

public import Silmaril.Data.TimeSeries.Datetime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Silmaril.Numeric.Duration.Fixed.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Numeric.UnixRepresentation.Thms

public section

namespace Silmaril.Proofs.Data.TimeSeries.Datetime

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.UnixRepresentation (CivilTime TickRounding WordFormat)
open Silmaril.Numeric.Duration

/-! ## Checked `Fin`-indexed traversal laws -/

theorem traverseFinOption_eq_some_iff {α : Type*} {n : Nat}
    {f : Fin n → Option α} {g : Fin n → α} :
    traverseFinOption f = some g ↔ ∀ i, f i = some (g i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      simp only [traverseFinOption, Option.some.injEq]
      funext i
      exact i.elim0
  | succ m ih =>
    constructor
    · intro h i
      cases h0 : f 0 with
      | none => simp [traverseFinOption, h0] at h
      | some head =>
        cases ht : traverseFinOption (fun j => f j.succ) with
        | none => simp [traverseFinOption, h0, ht] at h
        | some tail =>
          simp only [traverseFinOption, h0, ht, Option.some.injEq] at h
          subst h
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j
            simpa using (ih.mp ht) j
    · intro h
      have h0 : f 0 = some (g 0) := h 0
      have ht : traverseFinOption (fun j => f j.succ) = some (fun j => g j.succ) :=
        ih.mpr (fun j => h j.succ)
      simp only [traverseFinOption, h0, ht, Option.some.injEq]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem traverseFinOption_eq_none_iff {α : Type*} {n : Nat} {f : Fin n → Option α} :
    traverseFinOption f = none ↔ ∃ i, f i = none := by
  induction n with
  | zero =>
    simp [traverseFinOption]
  | succ m ih =>
    cases h0 : f 0 with
    | none =>
      simp only [traverseFinOption, h0, true_iff]
      exact ⟨0, h0⟩
    | some head =>
      cases ht : traverseFinOption (fun j => f j.succ) with
      | none =>
        simp only [traverseFinOption, h0, ht, true_iff]
        rcases ih.mp ht with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
      | some tail =>
        simp only [traverseFinOption, h0, ht, reduceCtorEq, false_iff, not_exists]
        intro i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j
          have hne := (traverseFinOption_eq_some_iff.mp ht) j
          simp [hne]

theorem traverseFinExcept_eq_ok_iff {ε α : Type*} {n : Nat}
    {f : Fin n → Except ε α} {g : Fin n → α} :
    traverseFinExcept f = .ok g ↔ ∀ i, f i = .ok (g i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      simp only [traverseFinExcept, Except.ok.injEq]
      funext i
      exact i.elim0
  | succ m ih =>
    constructor
    · intro h i
      cases h0 : f 0 with
      | error e =>
        simp [traverseFinExcept, h0] at h
      | ok head =>
        cases ht : traverseFinExcept (fun j => f j.succ) with
        | error e =>
          simp [traverseFinExcept, h0, ht] at h
        | ok tail =>
          simp only [traverseFinExcept, h0, ht, Except.ok.injEq] at h
          subst h
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j
            simpa using (ih.mp ht) j
    · intro h
      have h0 : f 0 = .ok (g 0) := h 0
      have ht : traverseFinExcept (fun j => f j.succ) = .ok (fun j => g j.succ) :=
        ih.mpr (fun j => h j.succ)
      simp only [traverseFinExcept, h0, ht, Except.ok.injEq]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem traverseFinExcept_exists_iff {ε α : Type*} {n : Nat} {f : Fin n → Except ε α} :
    (∃ g, traverseFinExcept f = .ok g) ↔ ∀ i, ∃ a, f i = .ok a := by
  constructor
  · rintro ⟨g, hg⟩ i
    exact ⟨g i, traverseFinExcept_eq_ok_iff.mp hg i⟩
  · intro h
    classical
    refine ⟨fun i => (h i).choose, traverseFinExcept_eq_ok_iff.mpr (fun i => (h i).choose_spec)⟩

theorem traverseFinExcept_eq_error_iff {ε α : Type*} {n : Nat}
    {f : Fin n → Except ε α} {e : ε} :
    traverseFinExcept f = .error e ↔ ∃ i, f i = .error e ∧ ∀ j < i, ∃ a, f j = .ok a := by
  induction n with
  | zero =>
    simp [traverseFinExcept]
  | succ m ih =>
    cases h0 : f 0 with
    | error e0 =>
      simp only [traverseFinExcept, h0, Except.error.injEq]
      constructor
      · rintro rfl
        exact ⟨0, h0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rintro ⟨i, hi, hprev⟩
        cases i using Fin.cases with
        | zero =>
          rw [h0] at hi
          exact Except.error.inj hi
        | succ j =>
          rcases hprev 0 (Fin.succ_pos j) with ⟨a, ha⟩
          rw [h0] at ha
          contradiction
    | ok head =>
      cases ht : traverseFinExcept (fun j => f j.succ) with
      | ok tail =>
        simp only [traverseFinExcept, h0, ht, reduceCtorEq, false_iff, not_exists, not_and]
        intro i hi _
        cases i using Fin.cases with
        | zero =>
          rw [h0] at hi
          contradiction
        | succ j =>
          have hok := traverseFinExcept_eq_ok_iff.mp ht j
          rw [hok] at hi
          contradiction
      | error e' =>
        simp only [traverseFinExcept, h0, ht, Except.error.injEq]
        constructor
        · rintro rfl
          rcases ih.mp ht with ⟨j, hj, hprev⟩
          refine ⟨j.succ, hj, fun k hk => ?_⟩
          cases k using Fin.cases with
          | zero => exact ⟨head, h0⟩
          | succ l => exact hprev l (Fin.succ_lt_succ_iff.mp hk)
        · rintro ⟨i, hi, hprev⟩
          cases i using Fin.cases with
          | zero =>
            rw [h0] at hi
            contradiction
          | succ j =>
            have herr : traverseFinExcept (fun l => f l.succ) = .error e :=
              ih.mpr ⟨j, hi, fun l hl => hprev l.succ (Fin.succ_lt_succ_iff.mpr hl)⟩
            rw [ht] at herr
            exact Except.error.inj herr

/-! ## Exact observation-time coordinate laws -/

theorem nanosecondsPerTick_pos (unit : TickUnit) : 0 < unit.nanosecondsPerTick := by
  cases unit <;> decide

theorem unitSeconds_pos (unit : TickUnit) : 0 < unitSeconds unit := by
  unfold unitSeconds
  have h : (0 : ℝ) < (unit.nanosecondsPerTick : ℝ) :=
    Int.cast_pos.mpr (nanosecondsPerTick_pos unit)
  positivity

theorem epochNanos_denote {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochNanos t.denote = epochNanos t := by
  simp [epochNanos, Ticks.denote, TickUnit.nanosecondsPerTick]

theorem epochNanos_ofEpochNanos (kind : Kind) (nanos : Int) :
    epochNanos (ofEpochNanos kind nanos) = nanos := by
  simp [epochNanos, ofEpochNanos, Ticks.denote, TickUnit.nanosecondsPerTick]

theorem ofEpochNanos_epochNanos {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    ofEpochNanos kind (epochNanos t) = t.denote := rfl

theorem epochSeconds_ofEpochNanos (kind : Kind) (nanos : Int) :
    epochSeconds (ofEpochNanos kind nanos) = (nanos : ℝ) / 1000000000 := by
  simp [epochSeconds, ofEpochNanos, Ticks.denote, TickUnit.nanosecondsPerTick]

theorem epochSeconds_eq_epochNanos_div {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochSeconds t = (epochNanos t : ℝ) / 1000000000 := rfl

theorem epochSeconds_denote {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochSeconds t.denote = epochSeconds t := by
  simp [epochSeconds, Ticks.denote, TickUnit.nanosecondsPerTick]

theorem epochSeconds_eq_ticks_mul {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochSeconds t = (t.ticks : ℝ) * unitSeconds unit := by
  simp only [epochSeconds, unitSeconds, Ticks.denote, Int.cast_mul]
  ring

theorem epochNanos_lt_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ < epochNanos t₂ ↔ t₁.ticks < t₂.ticks := by
  simp only [epochNanos, Ticks.denote]
  exact Int.mul_lt_mul_right (nanosecondsPerTick_pos unit)

theorem epochNanos_le_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ ≤ epochNanos t₂ ↔ t₁.ticks ≤ t₂.ticks := by
  simp only [epochNanos, Ticks.denote]
  exact Int.mul_le_mul_right (nanosecondsPerTick_pos unit)

theorem epochNanos_eq_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ = epochNanos t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    cases t₁; cases t₂
    simp only [epochNanos, Ticks.denote] at h
    exact congrArg Ticks.mk (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (nanosecondsPerTick_pos unit)) h)
  · rintro rfl
    rfl

theorem epochSeconds_lt_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₁ < epochSeconds t₂ ↔ t₁.ticks < t₂.ticks := by
  rw [← epochNanos_lt_iff]
  simp only [epochSeconds, epochNanos]
  constructor
  · intro h
    have hmul : (t₁.denote.ticks : ℝ) < (t₂.denote.ticks : ℝ) := by linarith
    exact Int.cast_lt.mp hmul
  · intro h
    have hmul : (t₁.denote.ticks : ℝ) < (t₂.denote.ticks : ℝ) := Int.cast_lt.mpr h
    linarith

theorem epochSeconds_le_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₁ ≤ epochSeconds t₂ ↔ t₁.ticks ≤ t₂.ticks := by
  rw [← epochNanos_le_iff]
  simp only [epochSeconds, epochNanos]
  constructor
  · intro h
    have hmul : (t₁.denote.ticks : ℝ) ≤ (t₂.denote.ticks : ℝ) := by linarith
    exact Int.cast_le.mp hmul
  · intro h
    have hmul : (t₁.denote.ticks : ℝ) ≤ (t₂.denote.ticks : ℝ) := Int.cast_le.mpr h
    linarith

theorem epochSeconds_injective {kind : Kind} {unit : TickUnit} :
    Function.Injective (epochSeconds (kind := kind) (unit := unit)) := by
  intro t₁ t₂ h
  apply (epochNanos_eq_iff t₁ t₂).mp
  have hcast : (t₁.denote.ticks : ℝ) = (t₂.denote.ticks : ℝ) := by
    simp only [epochSeconds] at h
    linarith
  exact Int.cast_injective hcast

theorem epochSeconds_sub {kind : Kind} {u₁ u₂ : TickUnit}
    (t₁ : Ticks kind u₁) (t₂ : Ticks kind u₂) :
    epochSeconds t₂ - epochSeconds t₁ = (nanoDiff t₁ t₂ : ℝ) / 1000000000 := by
  simp only [epochSeconds, nanoDiff, Int.cast_sub]
  ring

theorem epochSeconds_sub_sameUnit {kind : Kind} {unit : TickUnit}
    (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₂ - epochSeconds t₁ = (tickDiff t₁ t₂ : ℝ) * unitSeconds unit := by
  rw [epochSeconds_eq_ticks_mul, epochSeconds_eq_ticks_mul]
  simp only [tickDiff, Int.cast_sub]
  ring

theorem epochNanos_rescale {kind : Kind} {source target : TickUnit}
    {t : Ticks kind source} {t' : Ticks kind target}
    (h : t.rescale target = some t') :
    epochNanos t' = epochNanos t :=
  congrArg Ticks.ticks (Ticks.rescale_eq_some_iff.mp h).symm

theorem epochSeconds_rescale {kind : Kind} {source target : TickUnit}
    {t : Ticks kind source} {t' : Ticks kind target}
    (h : t.rescale target = some t') :
    epochSeconds t' = epochSeconds t := by
  simp only [epochSeconds, Ticks.rescale_eq_some_iff.mp h]

theorem between_exact_epochSeconds {kind : Kind} {u₁ u₂ : TickUnit}
    {period : Fixed.Period} {repr : Fixed.Representation}
    {start : Ticks kind u₁} {stop : Ticks kind u₂} {d : Fixed.Value period repr}
    (h : Fixed.between start stop period repr .exact = .ok d) :
    (epochSeconds stop - epochSeconds start) * (period.denominator : ℝ) =
      (d.scaled : ℝ) / 1000000000 := by
  have heq : (stop.denote.ticks - start.denote.ticks) * period.denominator = d.scaled :=
    Fixed.between_exact_eq_ok_iff.mp h
  rw [epochSeconds_sub]
  have hcast : ((stop.denote.ticks - start.denote.ticks : Int) : ℝ) * (period.denominator : ℝ) =
      (d.scaled : ℝ) := by
    exact_mod_cast heq
  change ((stop.denote.ticks - start.denote.ticks : Int) : ℝ) / 1000000000 *
      (period.denominator : ℝ) = (d.scaled : ℝ) / 1000000000
  rw [div_mul_eq_mul_div, hcast]

/-! ## Series conversion laws -/

variable {n : Nat} {kind : Kind} {source target unit : TickUnit} {Value : Type*}

private theorem series_ext {Time Value : Type*} {s₁ s₂ : Series n Time Value}
    (ht : s₁.timestamps = s₂.timestamps) (hv : s₁.values = s₂.values) : s₁ = s₂ := by
  change Series.ofColumns s₁.timestamps s₁.values = Series.ofColumns s₂.timestamps s₂.values
  rw [ht, hv]

theorem toEpochNanos_ofEpochNanosSeries (kind : Kind) (s : Series n Int Value) :
    toEpochNanos (ofEpochNanosSeries kind s) = s := by
  refine series_ext (funext fun i => ?_) rfl
  exact epochNanos_ofEpochNanos kind (s.timestamps i)

theorem ofEpochNanosSeries_toEpochNanos (s : Series n (Ticks kind unit) Value) :
    ofEpochNanosSeries kind (toEpochNanos s) = toNanoseconds s := rfl

theorem rescaleSeries?_eq_some_iff
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value} :
    rescaleSeries? target s = some s' ↔
      s'.values = s.values ∧ ∀ i, (s.timestamps i).denote = (s'.timestamps i).denote := by
  unfold rescaleSeries?
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨times, htrav, rfl⟩
    refine ⟨rfl, fun i => ?_⟩
    exact Ticks.rescale_eq_some_iff.mp (traverseFinOption_eq_some_iff.mp htrav i)
  · rintro ⟨hvals, hden⟩
    refine ⟨s'.timestamps, traverseFinOption_eq_some_iff.mpr (fun i =>
      Ticks.rescale_eq_some_iff.mpr (hden i)), ?_⟩
    exact series_ext rfl hvals.symm

theorem rescaleSeries?_roundtrip
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value}
    (h : rescaleSeries? target s = some s') :
    rescaleSeries? source s' = some s := by
  rcases rescaleSeries?_eq_some_iff.mp h with ⟨hvals, hden⟩
  exact rescaleSeries?_eq_some_iff.mpr ⟨hvals.symm, fun i => (hden i).symm⟩

theorem toEpochSeconds_rescaleSeries?
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value}
    (h : rescaleSeries? target s = some s') :
    toEpochSeconds s' = toEpochSeconds s := by
  rcases rescaleSeries?_eq_some_iff.mp h with ⟨hvals, hden⟩
  refine series_ext (funext fun i => ?_) hvals
  change epochSeconds (s'.timestamps i) = epochSeconds (s.timestamps i)
  simp only [epochSeconds, (hden i).symm]

theorem ofCivilTimes?_toCivilTimes (s : Series n (Ticks kind unit) Value) :
    ofCivilTimes? kind (toCivilTimes s) = some (toNanoseconds s) := by
  unfold ofCivilTimes?
  simp only [Option.map_eq_some_iff]
  refine ⟨fun i => (s.timestamps i).denote, ?_, ?_⟩
  · apply traverseFinOption_eq_some_iff.mpr
    intro i
    exact CivilTime.toTicks?_ofTicks (s.timestamps i)
  · exact series_ext rfl rfl

theorem toCivilTimes_ofCivilTimes?
    {s : Series n CivilTime Value} {s' : Series n (Ticks kind .nanosecond) Value}
    (h : ofCivilTimes? kind s = some s') :
    toCivilTimes s' = s := by
  unfold ofCivilTimes? at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨times, htrav, rfl⟩
  refine series_ext (funext fun i => ?_) rfl
  change CivilTime.ofTicks (times i) = s.timestamps i
  have hi : (s.timestamps i).toTicks? kind = some (times i) :=
    traverseFinOption_eq_some_iff.mp htrav i
  have hden : (times i).denote = times i := by
    cases times i
    simp [Ticks.denote, TickUnit.nanosecondsPerTick]
  exact CivilTime.ofTicks_toTicks? (by rwa [hden])

theorem toWordTimestamps_exact_eq_ok_iff {format : WordFormat}
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value} :
    toWordTimestamps format target .exact s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, (s.timestamps i).denote = (format.decode kind target (s'.timestamps i)).denote := by
  unfold toWordTimestamps
  cases htrav : traverseFinExcept (fun i => format.encode (s.timestamps i) target .exact) with
  | error e =>
    simp only [Except.map, reduceCtorEq, false_iff, not_and, not_forall]
    intro _
    rcases traverseFinExcept_eq_error_iff.mp htrav with ⟨i, hi, _⟩
    refine ⟨i, fun hden => ?_⟩
    have hok := WordFormat.encode_exact_eq_ok_iff.mpr hden
    rw [hok] at hi
    contradiction
  | ok payloads =>
    simp only [Except.map, Except.ok.injEq]
    constructor
    · rintro rfl
      refine ⟨rfl, fun i => ?_⟩
      exact WordFormat.encode_exact_eq_ok_iff.mp (traverseFinExcept_eq_ok_iff.mp htrav i)
    · rintro ⟨hvals, hden⟩
      refine series_ext (funext fun i => ?_) hvals.symm
      have h1 := traverseFinExcept_eq_ok_iff.mp htrav i
      have h2 := WordFormat.encode_exact_eq_ok_iff.mpr (hden i)
      rw [h1] at h2
      exact Except.ok.inj h2

theorem toWordTimestamps_ofWordTimestamps (format : WordFormat) (kind : Kind) (unit : TickUnit)
    (s : Series n format.Payload Value) :
    toWordTimestamps format unit .exact (ofWordTimestamps format kind unit s) = .ok s :=
  toWordTimestamps_exact_eq_ok_iff.mpr ⟨rfl, fun _ => rfl⟩

theorem toWordTimestamps_exact_roundtrip {format other : WordFormat}
    {s : Series n format.Payload Value} {s' : Series n other.Payload Value}
    (h : toWordTimestamps other target .exact (ofWordTimestamps format kind source s) = .ok s') :
    toWordTimestamps format source .exact (ofWordTimestamps other kind target s') = .ok s := by
  rcases toWordTimestamps_exact_eq_ok_iff.mp h with ⟨hvals, hden⟩
  exact toWordTimestamps_exact_eq_ok_iff.mpr ⟨hvals.symm, fun i => (hden i).symm⟩

theorem toEpochSeconds_ofWordTimestamps_toWordTimestamps {format : WordFormat}
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value}
    (h : toWordTimestamps format target .exact s = .ok s') :
    toEpochSeconds (ofWordTimestamps format kind target s') = toEpochSeconds s := by
  rcases toWordTimestamps_exact_eq_ok_iff.mp h with ⟨hvals, hden⟩
  refine series_ext (funext fun i => ?_) hvals
  change epochSeconds (format.decode kind target (s'.timestamps i)) = epochSeconds (s.timestamps i)
  simp only [epochSeconds, (hden i).symm]

end Silmaril.Proofs.Data.TimeSeries.Datetime
