module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Silmaril.Data.TimeSeries.Datetime.Defs
import Silmaril.Proofs.Data.TimeSeries.Datetime.Coordinates
import Silmaril.Proofs.Data.TimeSeries.Datetime.Schedule
import Silmaril.Proofs.Data.TimeSeries.Datetime.Discretization

/-! # Public theorem header for datetime-indexed series and floor discretization

Audit surface for:
- exact observation-time coordinates (`epochNanos`, `epochSeconds`, rescaling,
  civil datetime and bounded-word series conversions),
- uniform positive fixed-duration `TickSchedule` laws, bridges to
  `Operations.uniformTimes`, `forwardDiff`, `forwardSlope?`, and `interpolateGrid?`,
  regular vs sparse vs arbitrary irregular series, and bounded-word endpoint
  overflow checks,
- safe floor/bin discretization (including negative epoch times and cross-unit
  discretization), roundtrip, alignment, monotonicity, `UnixRepresentation.quantize`
  and `Gregorian.CivilDate` connections, and `TimeSeries.candidates` error bridges.
-/

public section

namespace Silmaril.Data.TimeSeries.Datetime

open scoped NNReal
open Silmaril.Data.TimeSeries
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.UnixRepresentation (CivilTime WordFormat)
open Silmaril.Numeric.Duration

/-! ## Checked `Fin`-indexed traversals -/

theorem traverseFinOption_eq_some_iff {α : Type*} {n : Nat}
    {f : Fin n → Option α} {g : Fin n → α} :
    traverseFinOption f = some g ↔ ∀ i, f i = some (g i) :=
  Proofs.Data.TimeSeries.Datetime.traverseFinOption_eq_some_iff

theorem traverseFinOption_eq_none_iff {α : Type*} {n : Nat} {f : Fin n → Option α} :
    traverseFinOption f = none ↔ ∃ i, f i = none :=
  Proofs.Data.TimeSeries.Datetime.traverseFinOption_eq_none_iff

theorem traverseFinExcept_eq_ok_iff {ε α : Type*} {n : Nat}
    {f : Fin n → Except ε α} {g : Fin n → α} :
    traverseFinExcept f = .ok g ↔ ∀ i, f i = .ok (g i) :=
  Proofs.Data.TimeSeries.Datetime.traverseFinExcept_eq_ok_iff

theorem traverseFinExcept_exists_iff {ε α : Type*} {n : Nat} {f : Fin n → Except ε α} :
    (∃ g, traverseFinExcept f = .ok g) ↔ ∀ i, ∃ a, f i = .ok a :=
  Proofs.Data.TimeSeries.Datetime.traverseFinExcept_exists_iff

theorem traverseFinExcept_eq_error_iff {ε α : Type*} {n : Nat}
    {f : Fin n → Except ε α} {e : ε} :
    traverseFinExcept f = .error e ↔ ∃ i, f i = .error e ∧ ∀ j < i, ∃ a, f j = .ok a :=
  Proofs.Data.TimeSeries.Datetime.traverseFinExcept_eq_error_iff

/-! ## Exact observation-time coordinates -/

theorem nanosecondsPerTick_pos (unit : TickUnit) : 0 < unit.nanosecondsPerTick :=
  Proofs.Data.TimeSeries.Datetime.nanosecondsPerTick_pos unit

theorem unitSeconds_pos (unit : TickUnit) : 0 < unitSeconds unit :=
  Proofs.Data.TimeSeries.Datetime.unitSeconds_pos unit

@[simp] theorem epochNanos_denote {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochNanos t.denote = epochNanos t :=
  Proofs.Data.TimeSeries.Datetime.epochNanos_denote t

@[simp] theorem epochSeconds_denote {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochSeconds t.denote = epochSeconds t :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_denote t

theorem epochSeconds_eq_ticks_mul {kind : Kind} {unit : TickUnit} (t : Ticks kind unit) :
    epochSeconds t = (t.ticks : ℝ) * unitSeconds unit :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_eq_ticks_mul t

theorem epochNanos_lt_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ < epochNanos t₂ ↔ t₁.ticks < t₂.ticks :=
  Proofs.Data.TimeSeries.Datetime.epochNanos_lt_iff t₁ t₂

theorem epochNanos_le_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ ≤ epochNanos t₂ ↔ t₁.ticks ≤ t₂.ticks :=
  Proofs.Data.TimeSeries.Datetime.epochNanos_le_iff t₁ t₂

theorem epochNanos_eq_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochNanos t₁ = epochNanos t₂ ↔ t₁ = t₂ :=
  Proofs.Data.TimeSeries.Datetime.epochNanos_eq_iff t₁ t₂

theorem epochSeconds_lt_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₁ < epochSeconds t₂ ↔ t₁.ticks < t₂.ticks :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_lt_iff t₁ t₂

theorem epochSeconds_le_iff {kind : Kind} {unit : TickUnit} (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₁ ≤ epochSeconds t₂ ↔ t₁.ticks ≤ t₂.ticks :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_le_iff t₁ t₂

theorem epochSeconds_injective {kind : Kind} {unit : TickUnit} :
    Function.Injective (epochSeconds (kind := kind) (unit := unit)) :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_injective

theorem epochSeconds_sub {kind : Kind} {u₁ u₂ : TickUnit}
    (t₁ : Ticks kind u₁) (t₂ : Ticks kind u₂) :
    epochSeconds t₂ - epochSeconds t₁ = (nanoDiff t₁ t₂ : ℝ) / 1000000000 :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_sub t₁ t₂

theorem epochSeconds_sub_sameUnit {kind : Kind} {unit : TickUnit}
    (t₁ t₂ : Ticks kind unit) :
    epochSeconds t₂ - epochSeconds t₁ = (tickDiff t₁ t₂ : ℝ) * unitSeconds unit :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_sub_sameUnit t₁ t₂

theorem epochNanos_rescale {kind : Kind} {source target : TickUnit}
    {t : Ticks kind source} {t' : Ticks kind target}
    (h : t.rescale target = some t') :
    epochNanos t' = epochNanos t :=
  Proofs.Data.TimeSeries.Datetime.epochNanos_rescale h

theorem epochSeconds_rescale {kind : Kind} {source target : TickUnit}
    {t : Ticks kind source} {t' : Ticks kind target}
    (h : t.rescale target = some t') :
    epochSeconds t' = epochSeconds t :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_rescale h

/-- Exact fixed-duration subtraction agrees with the real-second difference. -/
theorem between_exact_epochSeconds {kind : Kind} {u₁ u₂ : TickUnit}
    {period : Fixed.Period} {repr : Fixed.Representation}
    {start : Ticks kind u₁} {stop : Ticks kind u₂} {d : Fixed.Value period repr}
    (h : Fixed.between start stop period repr .exact = .ok d) :
    (epochSeconds stop - epochSeconds start) * (period.denominator : ℝ) =
      (d.scaled : ℝ) / 1000000000 :=
  Proofs.Data.TimeSeries.Datetime.between_exact_epochSeconds h

/-! ## Series coordinate, civil, and bounded-word conversions -/

section SeriesConversions

variable {n : Nat} {kind : Kind} {source target unit : TickUnit} {Value : Type*}

@[simp] theorem timestamps_toEpochNanos (s : Series n (Ticks kind unit) Value) :
    (toEpochNanos s).timestamps = fun i => epochNanos (s.timestamps i) := rfl

@[simp] theorem timestamps_toEpochSeconds (s : Series n (Ticks kind unit) Value) :
    (toEpochSeconds s).timestamps = fun i => epochSeconds (s.timestamps i) := rfl

@[simp] theorem values_toEpochSeconds (s : Series n (Ticks kind unit) Value) :
    (toEpochSeconds s).values = s.values := rfl

theorem rescaleSeries?_eq_some_iff
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value} :
    rescaleSeries? target s = some s' ↔
      s'.values = s.values ∧ ∀ i, (s.timestamps i).denote = (s'.timestamps i).denote :=
  Proofs.Data.TimeSeries.Datetime.rescaleSeries?_eq_some_iff

theorem rescaleSeries?_roundtrip
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value}
    (h : rescaleSeries? target s = some s') :
    rescaleSeries? source s' = some s :=
  Proofs.Data.TimeSeries.Datetime.rescaleSeries?_roundtrip h

theorem toEpochSeconds_rescaleSeries?
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind target) Value}
    (h : rescaleSeries? target s = some s') :
    toEpochSeconds s' = toEpochSeconds s :=
  Proofs.Data.TimeSeries.Datetime.toEpochSeconds_rescaleSeries? h

/-- Projecting ticks to uniform-day Gregorian civil fields and re-encoding recovers
    the nanosecond-normalized series. -/
@[simp] theorem ofCivilTimes?_toCivilTimes (s : Series n (Ticks kind unit) Value) :
    ofCivilTimes? kind (toCivilTimes s) = some (toNanoseconds s) :=
  Proofs.Data.TimeSeries.Datetime.ofCivilTimes?_toCivilTimes s

/-- Every valid civil-time series survives encoding to ticks and decoding back. -/
theorem toCivilTimes_ofCivilTimes?
    {s : Series n CivilTime Value} {s' : Series n (Ticks kind .nanosecond) Value}
    (h : ofCivilTimes? kind s = some s') :
    toCivilTimes s' = s :=
  Proofs.Data.TimeSeries.Datetime.toCivilTimes_ofCivilTimes? h

theorem toWordTimestamps_exact_eq_ok_iff {format : WordFormat}
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value} :
    toWordTimestamps format target .exact s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, (s.timestamps i).denote = (format.decode kind target (s'.timestamps i)).denote :=
  Proofs.Data.TimeSeries.Datetime.toWordTimestamps_exact_eq_ok_iff

@[simp] theorem toWordTimestamps_ofWordTimestamps (format : WordFormat) (kind : Kind)
    (unit : TickUnit) (s : Series n format.Payload Value) :
    toWordTimestamps format unit .exact (ofWordTimestamps format kind unit s) = .ok s :=
  Proofs.Data.TimeSeries.Datetime.toWordTimestamps_ofWordTimestamps format kind unit s

/-- A successful exact bounded-word series conversion reverses across widths and units. -/
theorem toWordTimestamps_exact_roundtrip {format other : WordFormat}
    {s : Series n format.Payload Value} {s' : Series n other.Payload Value}
    (h : toWordTimestamps other target .exact (ofWordTimestamps format kind source s) = .ok s') :
    toWordTimestamps format source .exact (ofWordTimestamps other kind target s') = .ok s :=
  Proofs.Data.TimeSeries.Datetime.toWordTimestamps_exact_roundtrip h

theorem toEpochSeconds_ofWordTimestamps_toWordTimestamps {format : WordFormat}
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value}
    (h : toWordTimestamps format target .exact s = .ok s') :
    toEpochSeconds (ofWordTimestamps format kind target s') = toEpochSeconds s :=
  Proofs.Data.TimeSeries.Datetime.toEpochSeconds_ofWordTimestamps_toWordTimestamps h

end SeriesConversions

/-! ## Uniform positive fixed-duration schedules, sparsity, and irregularity -/

namespace TickSchedule

variable {kind : Kind} {unit source : TickUnit}

@[simp] theorem atIndex_zero (schedule : TickSchedule kind unit) :
    schedule.atIndex 0 = schedule.origin :=
  Proofs.Data.TimeSeries.Datetime.atIndex_zero schedule

theorem atIndex_add (schedule : TickSchedule kind unit) (k m : Int) :
    (schedule.atIndex (k + m)).ticks = (schedule.atIndex k).ticks + m * schedule.step :=
  Proofs.Data.TimeSeries.Datetime.atIndex_add schedule k m

@[simp] theorem atIndex_shift (schedule : TickSchedule kind unit) (m k : Int) :
    (schedule.shift m).atIndex k = schedule.atIndex (m + k) :=
  Proofs.Data.TimeSeries.Datetime.atIndex_shift schedule m k

theorem atIndex_denote (schedule : TickSchedule kind unit) (k : Int) :
    (schedule.atIndex k).denote = schedule.denote.atIndex k :=
  Proofs.Data.TimeSeries.Datetime.atIndex_denote schedule k

theorem atIndex_lt_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks < (schedule.atIndex k₂).ticks ↔ k₁ < k₂ :=
  Proofs.Data.TimeSeries.Datetime.atIndex_lt_iff schedule k₁ k₂

theorem atIndex_le_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks ≤ (schedule.atIndex k₂).ticks ↔ k₁ ≤ k₂ :=
  Proofs.Data.TimeSeries.Datetime.atIndex_le_iff schedule k₁ k₂

theorem atIndex_injective (schedule : TickSchedule kind unit) :
    Function.Injective schedule.atIndex :=
  Proofs.Data.TimeSeries.Datetime.atIndex_injective schedule

theorem tickDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    tickDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.step :=
  Proofs.Data.TimeSeries.Datetime.tickDiff_atIndex schedule k₁ k₂

theorem nanoDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    nanoDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.stepNanos :=
  Proofs.Data.TimeSeries.Datetime.nanoDiff_atIndex schedule k₁ k₂

theorem epochSeconds_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    epochSeconds (schedule.atIndex k) =
      epochSeconds schedule.origin + (k : ℝ) * schedule.stepSeconds :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_atIndex schedule k

theorem ofFixedDuration?_eq_some_iff (origin : Ticks kind unit)
    {period : Fixed.Period} {repr : Fixed.Representation} (d : Fixed.Value period repr)
    (schedule : TickSchedule kind unit) :
    ofFixedDuration? origin d = some schedule ↔
      schedule.origin = origin ∧ d.SameDuration schedule.stepDuration :=
  Proofs.Data.TimeSeries.Datetime.ofFixedDuration?_eq_some_iff origin d schedule

@[simp] theorem ofFixedDuration?_stepDuration (schedule : TickSchedule kind unit) :
    ofFixedDuration? schedule.origin schedule.stepDuration = some schedule :=
  Proofs.Data.TimeSeries.Datetime.ofFixedDuration?_stepDuration schedule

/-- Thin bridge to `Operations.uniformTimes`: decoding a finite `TickSchedule` to exact
    real seconds produces the corresponding real uniform grid. -/
theorem epochSeconds_times (schedule : TickSchedule kind unit) (n : Nat) :
    (fun i => epochSeconds (schedule.times n i)) =
      Operations.uniformTimes (epochSeconds schedule.origin) schedule.stepSeconds n :=
  Proofs.Data.TimeSeries.Datetime.epochSeconds_times schedule n

@[simp] theorem adjacentTickGaps_times (schedule : TickSchedule kind unit) {n : Nat}
    (i : Fin (n - 1)) :
    adjacentTickGaps (schedule.times n) i = schedule.step :=
  Proofs.Data.TimeSeries.Datetime.adjacentTickGaps_times schedule i

@[simp] theorem adjacentNanoGaps_times (schedule : TickSchedule kind unit) {n : Nat}
    (i : Fin (n - 1)) :
    adjacentNanoGaps (schedule.times n) i = schedule.stepNanos :=
  Proofs.Data.TimeSeries.Datetime.adjacentNanoGaps_times schedule i

theorem forwardSlope?_ofSchedule {n : Nat} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (schedule : TickSchedule kind unit) (x : Fin n → A) (i : Fin (n - 1)) :
    Operations.forwardSlope? (toEpochSeconds (schedule.ofSchedule x)).timestamps x i =
      some (schedule.stepSeconds⁻¹ • Operations.forwardDiff x i) :=
  Proofs.Data.TimeSeries.Datetime.forwardSlope?_ofSchedule schedule x i

theorem onGrid_iff_exists (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.OnGrid t ↔ ∃ k : Int, schedule.atIndex k = t :=
  Proofs.Data.TimeSeries.Datetime.onGrid_iff_exists schedule t

theorem onGridNanos_iff_exists (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    schedule.OnGridNanos t ↔ ∃ k : Int, (schedule.atIndex k).denote = t.denote :=
  Proofs.Data.TimeSeries.Datetime.onGridNanos_iff_exists schedule t

theorem onGridNanos_sameUnit_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.OnGridNanos t ↔ schedule.OnGrid t :=
  Proofs.Data.TimeSeries.Datetime.onGridNanos_sameUnit_iff schedule t

theorem exactIndex?_eq_some_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit)
    (k : Int) :
    schedule.exactIndex? t = some k ↔ schedule.atIndex k = t :=
  Proofs.Data.TimeSeries.Datetime.exactIndex?_eq_some_iff schedule t k

theorem exactIndexOf?_eq_some_iff (schedule : TickSchedule kind unit) (t : Ticks kind source)
    (k : Int) :
    schedule.exactIndexOf? t = some k ↔ (schedule.atIndex k).denote = t.denote :=
  Proofs.Data.TimeSeries.Datetime.exactIndexOf?_eq_some_iff schedule t k

@[simp] theorem exactIndex?_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.exactIndex? (schedule.atIndex k) = some k :=
  (exactIndex?_eq_some_iff schedule (schedule.atIndex k) k).mpr rfl

@[simp] theorem exactIndexOf?_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.exactIndexOf? (schedule.atIndex k) = some k :=
  (exactIndexOf?_eq_some_iff schedule (schedule.atIndex k) k).mpr rfl

theorem isRegularOn_ofSchedule {n : Nat} {Value : Type*}
    (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    schedule.IsRegularOn (schedule.ofSchedule values) := fun _ => rfl

theorem isSparseOn_ofSparseSchedule {n : Nat} {Value : Type*}
    (schedule : TickSchedule kind unit) (indices : Fin n → Int) (values : Fin n → Value) :
    schedule.IsSparseOn (schedule.ofSparseSchedule indices values) :=
  fun i => (onGrid_iff_exists schedule _).mpr ⟨indices i, rfl⟩

theorem isRegularOn_implies_isSparseOn {n : Nat} {Value : Type*}
    (schedule : TickSchedule kind unit) {s : Series n (Ticks kind unit) Value}
    (h : schedule.IsRegularOn s) :
    schedule.IsSparseOn s :=
  fun i => (onGrid_iff_exists schedule _).mpr ⟨i.val, (h i).symm⟩

theorem isRegularOn_iff_origin_and_gaps {n : Nat} {Value : Type*} (hn : 0 < n)
    (schedule : TickSchedule kind unit) (s : Series n (Ticks kind unit) Value) :
    schedule.IsRegularOn s ↔
      s.timestamps ⟨0, hn⟩ = schedule.origin ∧
        ∀ i : Fin (n - 1), adjacentTickGaps s.timestamps i = schedule.step :=
  Proofs.Data.TimeSeries.Datetime.isRegularOn_iff_origin_and_gaps hn schedule s

/-- Adjacent gaps of a sparse selection are exact integer multiples `(skipped + 1) * step`. -/
theorem adjacentTickGaps_select {n : Nat} (schedule : TickSchedule kind unit)
    (indices : Fin n → Int) (i : Fin (n - 1)) :
    adjacentTickGaps (schedule.select indices) i = (skippedTicks indices i + 1) * schedule.step :=
  Proofs.Data.TimeSeries.Datetime.adjacentTickGaps_select schedule indices i

theorem strictlyIncreasing_times (schedule : TickSchedule kind unit) (n : Nat) :
    StrictlyIncreasing (schedule.times n) :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_times schedule n

theorem strictlyIncreasing_select_iff {n : Nat} (schedule : TickSchedule kind unit)
    (indices : Fin n → Int) :
    StrictlyIncreasing (schedule.select indices) ↔ StrictMono indices :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_select_iff schedule indices

theorem hasIrregularGaps_implies_not_isRegularOn {n : Nat} {Value : Type*}
    (schedule : TickSchedule kind unit) {s : Series n (Ticks kind unit) Value}
    (hirr : HasIrregularGaps s.timestamps) :
    ¬ schedule.IsRegularOn s :=
  Proofs.Data.TimeSeries.Datetime.hasIrregularGaps_implies_not_isRegularOn schedule hirr

/-! ### Bounded-word schedule overflow laws -/

theorem atIndexBounded_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (k : Int) (payload : format.Payload) :
    schedule.atIndexBounded format k = .ok payload ↔
      format.decode kind unit payload = schedule.atIndex k :=
  Proofs.Data.TimeSeries.Datetime.atIndexBounded_eq_ok_iff schedule format k payload

theorem atIndexBounded_eq_outOfRange_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (k : Int) :
    schedule.atIndexBounded format k = .error .outOfRange ↔
      ¬ format.InRange (schedule.atIndex k).ticks :=
  Proofs.Data.TimeSeries.Datetime.atIndexBounded_eq_outOfRange_iff schedule format k

theorem timesBounded_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    {n : Nat} (payloads : Fin n → format.Payload) :
    schedule.timesBounded format n = .ok payloads ↔
      ∀ i, format.decode kind unit (payloads i) = schedule.times n i :=
  Proofs.Data.TimeSeries.Datetime.timesBounded_eq_ok_iff schedule format payloads

theorem timesBounded_exists_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (n : Nat) :
    (∃ payloads, schedule.timesBounded format n = .ok payloads) ↔
      ∀ i : Fin n, format.InRange (schedule.atIndex i.val).ticks :=
  Proofs.Data.TimeSeries.Datetime.timesBounded_exists_iff schedule format n

/-- O(1) endpoint overflow criterion: a nonempty uniform schedule fits in `format` if and only
    if both its origin and its last tick lie in `format.InRange`. -/
theorem timesBounded_exists_iff_endpoints (schedule : TickSchedule kind unit)
    (format : WordFormat) {n : Nat} (hn : 0 < n) :
    (∃ payloads, schedule.timesBounded format n = .ok payloads) ↔
      format.InRange schedule.origin.ticks ∧
        format.InRange (schedule.atIndex (n - 1 : Nat)).ticks :=
  Proofs.Data.TimeSeries.Datetime.timesBounded_exists_iff_endpoints schedule format hn

/-! ### Floor / bin discretization laws (all valid on negative epoch times) -/

theorem binResidual_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ schedule.binResidual t ∧ schedule.binResidual t < schedule.step :=
  Proofs.Data.TimeSeries.Datetime.binResidual_bounds schedule t

theorem floorTick_add_residual (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    (schedule.floorTick t).ticks + schedule.binResidual t = t.ticks :=
  Proofs.Data.TimeSeries.Datetime.floorTick_add_residual schedule t

theorem inBin_binIndex (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.InBin (schedule.binIndex t) t :=
  Proofs.Data.TimeSeries.Datetime.inBin_binIndex schedule t

/-- Half-open bin partition characterization: `binIndex t = k` iff `atIndex k ≤ t < atIndex (k+1)`. -/
theorem binIndex_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) (k : Int) :
    schedule.binIndex t = k ↔ schedule.InBin k t :=
  Proofs.Data.TimeSeries.Datetime.binIndex_eq_iff schedule t k

theorem floorTick_error_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ t.ticks - (schedule.floorTick t).ticks ∧
      t.ticks - (schedule.floorTick t).ticks < schedule.step :=
  Proofs.Data.TimeSeries.Datetime.floorTick_error_bounds schedule t

@[simp] theorem binIndex_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.binIndex (schedule.atIndex k) = k :=
  Proofs.Data.TimeSeries.Datetime.binIndex_atIndex schedule k

@[simp] theorem floorTick_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.floorTick (schedule.atIndex k) = schedule.atIndex k :=
  Proofs.Data.TimeSeries.Datetime.floorTick_atIndex schedule k

theorem floorTick_onGrid (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.OnGrid (schedule.floorTick t) :=
  Proofs.Data.TimeSeries.Datetime.floorTick_onGrid schedule t

@[simp] theorem floorTick_idempotent (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick (schedule.floorTick t) = schedule.floorTick t :=
  Proofs.Data.TimeSeries.Datetime.floorTick_idempotent schedule t

theorem floorTick_eq_self_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick t = t ↔ schedule.OnGrid t :=
  Proofs.Data.TimeSeries.Datetime.floorTick_eq_self_iff schedule t

theorem binIndex_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    schedule.binIndex t₁ ≤ schedule.binIndex t₂ :=
  Proofs.Data.TimeSeries.Datetime.binIndex_mono schedule h

theorem floorTick_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    (schedule.floorTick t₁).ticks ≤ (schedule.floorTick t₂).ticks :=
  Proofs.Data.TimeSeries.Datetime.floorTick_mono schedule h

/-- Exact translation equivariance across arbitrary positive or negative multiples of `step`,
    including crossing the Unix epoch zero. -/
theorem binIndex_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.binIndex ⟨t.ticks + m * schedule.step⟩ = schedule.binIndex t + m :=
  Proofs.Data.TimeSeries.Datetime.binIndex_add_mul_step schedule t m

theorem floorTick_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.floorTick ⟨t.ticks + m * schedule.step⟩ =
      ⟨(schedule.floorTick t).ticks + m * schedule.step⟩ :=
  Proofs.Data.TimeSeries.Datetime.floorTick_add_mul_step schedule t m

theorem binResidualNanos_bounds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ schedule.binResidualNanos t ∧ schedule.binResidualNanos t < schedule.stepNanos :=
  Proofs.Data.TimeSeries.Datetime.binResidualNanos_bounds schedule t

theorem inBinNanos_binIndexOf (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    schedule.InBinNanos (schedule.binIndexOf t) t :=
  Proofs.Data.TimeSeries.Datetime.inBinNanos_binIndexOf schedule t

theorem binIndexOf_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind source) (k : Int) :
    schedule.binIndexOf t = k ↔ schedule.InBinNanos k t :=
  Proofs.Data.TimeSeries.Datetime.binIndexOf_eq_iff schedule t k

@[simp] theorem binIndexOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.binIndexOf t = schedule.binIndex t :=
  Proofs.Data.TimeSeries.Datetime.binIndexOf_sameUnit schedule t

@[simp] theorem floorTickOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTickOf t = schedule.floorTick t :=
  Proofs.Data.TimeSeries.Datetime.floorTickOf_sameUnit schedule t

theorem floorTickOf_error_nanos (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ t.denote.ticks - (schedule.floorTickOf t).denote.ticks ∧
      t.denote.ticks - (schedule.floorTickOf t).denote.ticks < schedule.stepNanos :=
  Proofs.Data.TimeSeries.Datetime.floorTickOf_error_nanos schedule t

theorem floorTickOf_error_seconds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ epochSeconds t - epochSeconds (schedule.floorTickOf t) ∧
      epochSeconds t - epochSeconds (schedule.floorTickOf t) < schedule.stepSeconds :=
  Proofs.Data.TimeSeries.Datetime.floorTickOf_error_seconds schedule t

theorem nndist_floorTickOf_le (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    nndist (epochSeconds t) (epochSeconds (schedule.floorTickOf t)) ≤ schedule.stepBudget :=
  Proofs.Data.TimeSeries.Datetime.nndist_floorTickOf_le schedule t

theorem floorTickOf_denote_eq_self_iff (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    (schedule.floorTickOf t).denote = t.denote ↔ schedule.OnGridNanos t :=
  Proofs.Data.TimeSeries.Datetime.floorTickOf_denote_eq_self_iff schedule t

theorem binIndexOf_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : t₁.denote.ticks ≤ t₂.denote.ticks) :
    schedule.binIndexOf t₁ ≤ schedule.binIndexOf t₂ :=
  Proofs.Data.TimeSeries.Datetime.binIndexOf_mono schedule h

theorem binIndexOf_lt_of_step_le (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : schedule.stepNanos ≤ t₂.denote.ticks - t₁.denote.ticks) :
    schedule.binIndexOf t₁ < schedule.binIndexOf t₂ :=
  Proofs.Data.TimeSeries.Datetime.binIndexOf_lt_of_step_le schedule h

/-- Real-time floor indexing agrees identically with exact integer floor indexing on `Ticks`. -/
@[simp] theorem floorRealIndex_epochSeconds (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    schedule.floorRealIndex (epochSeconds t) = schedule.binIndexOf t :=
  Proofs.Data.TimeSeries.Datetime.floorRealIndex_epochSeconds schedule t

@[simp] theorem floorRealTick_epochSeconds (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    schedule.floorRealTick (epochSeconds t) = schedule.floorTickOf t :=
  Proofs.Data.TimeSeries.Datetime.floorRealTick_epochSeconds schedule t

theorem floorRealTick_error_seconds (schedule : TickSchedule kind unit) (t : ℝ) :
    0 ≤ t - epochSeconds (schedule.floorRealTick t) ∧
      t - epochSeconds (schedule.floorRealTick t) < schedule.stepSeconds :=
  Proofs.Data.TimeSeries.Datetime.floorRealTick_error_seconds schedule t

/-- Unit-step epoch floor discretization coincides with `UnixRepresentation.quantize .floor`. -/
theorem epochUnit_floorTickOf_eq_quantize_floor (kind : Kind) (source target : TickUnit)
    (t : Ticks kind source) :
    some ((epochUnit kind target).floorTickOf t) =
      Silmaril.Numeric.UnixRepresentation.quantize t target .floor :=
  Proofs.Data.TimeSeries.Datetime.epochUnit_floorTickOf_eq_quantize_floor kind source target t

/-- Flooring onto uniform 86,400-second days aligns with proleptic Gregorian civil dates,
    including for negative pre-1970 epoch times. -/
theorem uniformDays_binIndexOf_civilDate (kind : Kind) (unit : TickUnit) (t : Ticks kind unit) :
    CivilDate.ofEpochDay ((uniformDays kind).binIndexOf t) = (CivilTime.ofTicks t).date :=
  Proofs.Data.TimeSeries.Datetime.uniformDays_binIndexOf_civilDate kind unit t

theorem uniformDays_atIndex_civilTime (kind : Kind) (day : Int) :
    CivilTime.ofTicks ((uniformDays kind).atIndex day) =
      ⟨CivilDate.ofEpochDay day, 0, 0, 0, ⟨0, by decide⟩⟩ :=
  Proofs.Data.TimeSeries.Datetime.uniformDays_atIndex_civilTime kind day

/-! ### Series-level discretization, roundtrip, overflow, and candidate bridges -/

section SeriesDiscretization

variable {n : Nat} {Value Ideal : Type*}

theorem discretize_isSparseOn (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) :
    schedule.IsSparseOn (schedule.discretize s) :=
  Proofs.Data.TimeSeries.Datetime.discretize_isSparseOn schedule s

@[simp] theorem discretize_ofSchedule (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    schedule.discretize (schedule.ofSchedule values) = schedule.ofSchedule values :=
  Proofs.Data.TimeSeries.Datetime.discretize_ofSchedule schedule values

@[simp] theorem discretize_ofSparseSchedule (schedule : TickSchedule kind unit)
    (indices : Fin n → Int) (values : Fin n → Value) :
    schedule.discretize (schedule.ofSparseSchedule indices values) =
      schedule.ofSparseSchedule indices values :=
  Proofs.Data.TimeSeries.Datetime.discretize_ofSparseSchedule schedule indices values

theorem discretize_nondecreasing (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value} (h : Nondecreasing s.timestamps) :
    Nondecreasing (schedule.discretize s).timestamps :=
  Proofs.Data.TimeSeries.Datetime.discretize_nondecreasing schedule h

/-- Discretization preserves strict monotonicity whenever consecutive observations are
    separated by at least one schedule step. -/
theorem discretize_strictlyIncreasing_of_gaps (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value}
    (h : ∀ i : Fin (n - 1), schedule.stepNanos ≤ adjacentNanoGaps s.timestamps i) :
    StrictlyIncreasing (schedule.discretize s).timestamps :=
  Proofs.Data.TimeSeries.Datetime.discretize_strictlyIncreasing_of_gaps schedule h

theorem discretizeExact?_eq_some_iff (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind unit) Value} :
    schedule.discretizeExact? s = some s' ↔
      schedule.IsSparseOnNanos s ∧ s' = schedule.discretize s :=
  Proofs.Data.TimeSeries.Datetime.discretizeExact?_eq_some_iff schedule

theorem discretizeWord_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value} :
    schedule.discretizeWord format s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, format.decode kind unit (s'.timestamps i) = schedule.floorTickOf (s.timestamps i) :=
  Proofs.Data.TimeSeries.Datetime.discretizeWord_eq_ok_iff schedule format

/-- Checked bounded-word discretization succeeds iff every floor-binned timestamp fits in
    `format` (catching negative underflow even when input timestamps were in range). -/
theorem discretizeWord_exists_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (s : Series n (Ticks kind source) Value) :
    (∃ s', schedule.discretizeWord format s = .ok s') ↔
      ∀ i, format.InRange (schedule.floorTickOf (s.timestamps i)).ticks :=
  Proofs.Data.TimeSeries.Datetime.discretizeWord_exists_iff schedule format s

/-- Candidate-curve bridge: a signal compatible with the original observation times within
    `valueBudget` is admitted for the floor-discretized series with time budget `stepBudget`. -/
theorem discretize_mem_candidates [PseudoMetricSpace Ideal]
    (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value)
    (decodeValue : Value → Ideal) {f : ℝ → Ideal}
    {validTimes : (Fin n → ℝ) → Prop}
    (hvalid : validTimes (fun i => epochSeconds (s.timestamps i)))
    {eligible : Series n (Ticks kind unit) Value → (ℝ → Ideal) → Prop}
    (heligible : eligible (schedule.discretize s) f)
    {valueBudget : ℝ≥0}
    (hv : ∀ i, nndist (f (epochSeconds (s.timestamps i))) (decodeValue (s.values i)) ≤ valueBudget) :
    f ∈ candidates (errorModel decodeValue) (schedule.discretize s) validTimes
      ⟨schedule.stepBudget, valueBudget⟩ eligible :=
  Proofs.Data.TimeSeries.Datetime.discretize_mem_candidates
    schedule s decodeValue hvalid heligible hv

/-- Evaluating a `K`-Lipschitz candidate at each floor-discretized bin timestamp adds at most
    `K * schedule.stepBudget` to the latent-time value error. -/
theorem discretize_recorded_value_error_le [PseudoMetricSpace Ideal]
    (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value)
    (decodeValue : Value → Ideal) {f : ℝ → Ideal} {K : ℝ≥0} (hf : LipschitzWith K f)
    {validTimes : (Fin n → ℝ) → Prop}
    (hvalid : validTimes (fun i => epochSeconds (s.timestamps i)))
    {eligible : Series n (Ticks kind unit) Value → (ℝ → Ideal) → Prop}
    (heligible : eligible (schedule.discretize s) f)
    {valueBudget : ℝ≥0}
    (hv : ∀ i, nndist (f (epochSeconds (s.timestamps i))) (decodeValue (s.values i)) ≤ valueBudget)
    (i : Fin n) :
    nndist (f (epochSeconds ((schedule.discretize s).timestamps i))) (decodeValue (s.values i)) ≤
      valueBudget + K * schedule.stepBudget :=
  Proofs.Data.TimeSeries.Datetime.discretize_recorded_value_error_le
    schedule s decodeValue hf hvalid heligible hv i

end SeriesDiscretization

end TickSchedule

/-! ## Irregular explicit-timestamp series bridges -/

section IrregularBridges

variable {n : Nat} {kind : Kind} {unit : TickUnit}

theorem forwardDiff_epochSeconds (times : Fin n → Ticks kind unit) (i : Fin (n - 1)) :
    Operations.forwardDiff (fun j => epochSeconds (times j)) i =
      (adjacentNanoGaps times i : ℝ) / 1000000000 :=
  Proofs.Data.TimeSeries.Datetime.forwardDiff_epochSeconds times i

theorem forwardDiff_epochSeconds_sameUnit (times : Fin n → Ticks kind unit) (i : Fin (n - 1)) :
    Operations.forwardDiff (fun j => epochSeconds (times j)) i =
      (adjacentTickGaps times i : ℝ) * unitSeconds unit :=
  Proofs.Data.TimeSeries.Datetime.forwardDiff_epochSeconds_sameUnit times i

theorem strictlyIncreasing_iff_adjacentTickGaps_pos (times : Fin n → Ticks kind unit) :
    StrictlyIncreasing times ↔ ∀ i : Fin (n - 1), 0 < adjacentTickGaps times i :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_iff_adjacentTickGaps_pos times

theorem nondecreasing_iff_adjacentTickGaps_nonneg (times : Fin n → Ticks kind unit) :
    Nondecreasing times ↔ ∀ i : Fin (n - 1), 0 ≤ adjacentTickGaps times i :=
  Proofs.Data.TimeSeries.Datetime.nondecreasing_iff_adjacentTickGaps_nonneg times

theorem strictlyIncreasing_epochSeconds_injective {times : Fin n → Ticks kind unit}
    (hinc : StrictlyIncreasing times) :
    Function.Injective (fun i => epochSeconds (times i)) :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_epochSeconds_injective hinc

theorem strictlyIncreasing_forwardSlope?_isSome {A : Type*} [AddCommGroup A] [Module ℝ A]
    {times : Fin n → Ticks kind unit} (hinc : StrictlyIncreasing times)
    (x : Fin n → A) (i : Fin (n - 1)) :
    (Operations.forwardSlope? (fun j => epochSeconds (times j)) x i).isSome = true :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_forwardSlope?_isSome hinc x i

theorem strictlyIncreasing_interpolateGrid?_sample {A : Type*} [AddCommGroup A] [Module ℝ A]
    {times : Fin n → Ticks kind unit} (hinc : StrictlyIncreasing times)
    (x : Fin n → A) (i : Fin n) :
    Operations.interpolateGrid? (fun j => epochSeconds (times j)) x (epochSeconds (times i)) =
      some (x i) :=
  Proofs.Data.TimeSeries.Datetime.strictlyIncreasing_interpolateGrid?_sample hinc x i

end IrregularBridges

end Silmaril.Data.TimeSeries.Datetime
