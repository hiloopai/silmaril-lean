module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Order.Fin.Basic
public import Silmaril.Data.TimeSeries.Defs
public import Silmaril.Data.TimeSeries.Operations.Defs
public import Silmaril.Data.TimeSeries.Quantization.Defs
public import Silmaril.Data.TimeSeries.Sampling.Defs

/-!
# Regular tick grids, irregular gap schedules, and floor/Euclidean discretization

Relates complete uniformly ticked finite series to irregular timestamp and positive-gap
schedules, provides real floor-bin discretization and computable integer Euclidean-division
discretization for epoch coordinates, and lifts reindexing and discretization onto `Series`
while preserving observation order and same-cell collisions.
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries.Grid

/-- A uniform affine tick grid with an origin and step in an additive monoid. -/
structure TickGrid (T : Type*) where
  origin : T
  step : T

namespace TickGrid

variable {T T₁ T₂ Value : Type*}

/-- Natural-indexed tick position `origin + k • step`. -/
def atNat [AddMonoid T] (g : TickGrid T) (k : ℕ) : T :=
  g.origin + k • g.step

/-- Integer-indexed tick position `origin + k • step`, supporting negative offsets. -/
def atInt [AddCommGroup T] (g : TickGrid T) (k : ℤ) : T :=
  g.origin + k • g.step

/-- Complete contiguous finite schedule of ticks `0, 1, …, n - 1`. -/
def schedule [AddMonoid T] (g : TickGrid T) (n : ℕ) : Fin n → T :=
  fun i => g.atNat i.val

/-- Evaluate the grid at an arbitrary natural tick selection.
Nonconsecutive ticks produce irregular gaps. -/
def select [AddMonoid T] (g : TickGrid T) {m : ℕ} (ticks : Fin m → ℕ) : Fin m → T :=
  fun i => g.atNat (ticks i)

/-- Evaluate the grid at an arbitrary integer tick selection. -/
def selectInt [AddCommGroup T] (g : TickGrid T) {m : ℕ} (ticks : Fin m → ℤ) : Fin m → T :=
  fun i => g.atInt (ticks i)

/-- Shift the grid origin forward by `k` natural ticks while keeping the same step. -/
def shiftNat [AddMonoid T] (g : TickGrid T) (k : ℕ) : TickGrid T :=
  ⟨g.atNat k, g.step⟩

/-- Map both origin and step along a coordinate conversion. -/
def map (f : T₁ → T₂) (g : TickGrid T₁) : TickGrid T₂ :=
  ⟨f g.origin, f g.step⟩

/-- Predicate stating that `t` lands exactly on some integer tick of `g`. -/
def OnGrid [AddCommGroup T] (g : TickGrid T) (t : T) : Prop :=
  ∃ k : ℤ, g.atInt k = t

/-- Expand a complete uniformly ticked finite value sequence into a `Series`. -/
def expandSeries [AddMonoid T] (g : TickGrid T) {n : ℕ} (values : Fin n → Value) :
    Series n T Value :=
  Series.ofColumns (g.schedule n) values

/-- Expand a value sequence indexed by explicit (possibly sparse) natural ticks into a `Series`. -/
def expandSparseSeries [AddMonoid T] (g : TickGrid T) {m : ℕ} (ticks : Fin m → ℕ)
    (values : Fin m → Value) : Series m T Value :=
  Series.ofColumns (g.select ticks) values

end TickGrid

/-- A uniform tick grid with a strictly positive step. -/
structure PosTickGrid (T : Type*) [Zero T] [LT T] extends TickGrid T where
  step_pos : 0 < step

namespace PosTickGrid

variable {T : Type*}

/-- Shift a positive-step grid forward by `k` natural ticks. -/
def shiftNat [AddMonoid T] [Zero T] [LT T] (g : PosTickGrid T) (k : ℕ) : PosTickGrid T :=
  ⟨g.toTickGrid.shiftNat k, g.step_pos⟩

/-- Coerce an integer positive-step grid to a real positive-step grid. -/
def toReal (g : PosTickGrid ℤ) : PosTickGrid ℝ :=
  ⟨⟨(g.origin : ℝ), (g.step : ℝ)⟩, Int.cast_pos.mpr g.step_pos⟩

/-- View a `Quantization.Uniform` grid as a `PosTickGrid ℝ` at the given origin (default `0`). -/
def ofUniform (u : Quantization.Uniform) (origin : ℝ := 0) : PosTickGrid ℝ :=
  ⟨⟨origin, u.step⟩, u.step_pos⟩

end PosTickGrid

/-- Adjacent ticks step by exactly `1`. Holds vacuously for empty (`m = 0`) and singleton (`m = 1`)
selections; for `m ≥ 2`, distinguishes contiguous windows from sparse selections with gaps. -/
def IsContiguousTicks {m : ℕ} (ticks : Fin m → ℕ) : Prop :=
  ∀ i : Fin (m - 1), ticks (Operations.segmentRight i) = ticks (Operations.segmentLeft i) + 1

/-- Index map selecting the contiguous length-`m` slice starting at `offset` inside `Fin n`. -/
def sliceIndex (offset : ℕ) {m n : ℕ} (h : offset + m ≤ n) : Fin m → Fin n :=
  fun i => ⟨offset + i.val, by omega⟩

/-- Reconstruct `k + 1` timestamps from an initial timestamp and `k` adjacent gaps by
cumulative addition: `t 0 = start` and `t (i + 1) = t i + gaps i`. -/
def ofGaps {T : Type*} [AddMonoid T] (start : T) {k : ℕ} (gaps : Fin k → T) :
    Fin (k + 1) → T :=
  Fin.induction start (fun i prev => prev + gaps i)

/-- Finite strictly ordered timestamps of length `n` (including empty and singleton schedules). -/
structure StrictSchedule (n : ℕ) (T : Type*) [Preorder T] where
  times : Fin n → T
  strictMono : StrictMono times

/-- A nonempty strictly increasing schedule stored as an initial timestamp plus `k` strictly
positive adjacent gaps, representing `k + 1` timestamps. -/
structure GapSchedule (k : ℕ) (T : Type*) [Zero T] [LT T] where
  start : T
  gaps : Fin k → T
  gaps_pos : ∀ i, 0 < gaps i

namespace StrictSchedule

variable {n k : ℕ} {T : Type*}

/-- Checked constructor validating strict ordering by inspecting adjacent pairs. -/
def ofTimes? [LinearOrder T] [DecidableLT T] (times : Fin n → T) :
    Option (StrictSchedule n T) :=
  if h : ∀ i : Fin (n - 1), times (Operations.segmentLeft i) < times (Operations.segmentRight i) then
    some ⟨times, by
      cases n with
      | zero => intro i; exact i.elim0
      | succ m =>
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        exact h i⟩
  else
    none

/-- Convert a nonempty strictly ordered schedule into its initial timestamp and positive gaps. -/
def toGapSchedule [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (s : StrictSchedule (k + 1) T) : GapSchedule k T where
  start := s.times 0
  gaps := Operations.forwardDiff s.times
  gaps_pos i := sub_pos.mpr (s.strictMono (show Operations.segmentLeft (n := k + 1) i <
    Operations.segmentRight (n := k + 1) i by
      simp [Operations.segmentLeft, Operations.segmentRight]))

end StrictSchedule

namespace GapSchedule

variable {k : ℕ} {T Value : Type*}

/-- Reconstruct explicit timestamps from the initial timestamp and positive gaps. -/
def toTimes [AddMonoid T] [LT T] (s : GapSchedule k T) : Fin (k + 1) → T :=
  ofGaps s.start s.gaps

/-- Checked constructor validating that every gap is strictly positive. -/
def ofStartGaps? [Zero T] [LT T] [DecidableLT T] (start : T) (gaps : Fin k → T) :
    Option (GapSchedule k T) :=
  if h : ∀ i, 0 < gaps i then some ⟨start, gaps, h⟩ else none

/-- Convert a positive-gap schedule into an explicit strictly ordered schedule. -/
def toStrictSchedule [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (s : GapSchedule k T) : StrictSchedule (k + 1) T where
  times := s.toTimes
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    change ofGaps s.start s.gaps i.castSucc < ofGaps s.start s.gaps i.castSucc + s.gaps i
    exact lt_add_of_pos_right _ (s.gaps_pos i)

/-- Checked conversion from raw timestamps to an initial timestamp and positive gaps. -/
def ofTimes? [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T]
    (times : Fin (k + 1) → T) : Option (GapSchedule k T) :=
  (StrictSchedule.ofTimes? times).map StrictSchedule.toGapSchedule

/-- Expand a value sequence on a positive-gap schedule into an explicit `Series`. -/
def expandSeries [AddMonoid T] [LT T] (s : GapSchedule k T) (values : Fin (k + 1) → Value) :
    Series (k + 1) T Value :=
  Series.ofColumns s.toTimes values

end GapSchedule

namespace PosTickGrid

variable {T : Type*}

/-- A positive-step grid's complete finite schedule as a `StrictSchedule`. -/
def toStrictSchedule [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (g : PosTickGrid T) (n : ℕ) : StrictSchedule n T where
  times := g.schedule n
  strictMono := by
    cases n with
    | zero => intro i; exact i.elim0
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      change g.origin + i.val • g.step < g.origin + (i.val + 1) • g.step
      rw [succ_nsmul]
      simpa [add_assoc] using lt_add_of_pos_right (g.origin + i.val • g.step) g.step_pos

/-- A positive-step grid's complete nonempty schedule as a constant-gap `GapSchedule`. -/
def toGapSchedule [Zero T] [LT T] (g : PosTickGrid T) (k : ℕ) : GapSchedule k T :=
  ⟨g.origin, fun _ => g.step, fun _ => g.step_pos⟩

/-- A strictly increasing natural tick selection as a positive-gap schedule whose gaps are
positive natural multiples of `g.step`. -/
def selectGapSchedule [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (g : PosTickGrid T) {k : ℕ} (ticks : Fin (k + 1) → ℕ) (ht : StrictMono ticks) :
    GapSchedule k T where
  start := g.atNat (ticks 0)
  gaps i := (ticks i.succ - ticks i.castSucc) • g.step
  gaps_pos i := by
    have hlt : ticks i.castSucc < ticks i.succ := ht (Fin.castSucc_lt_succ (i := i))
    exact nsmul_pos g.step_pos (Nat.sub_ne_zero_of_lt hlt)

/-! ### Real floor-bin discretization

Assigns each real `t` to the unique half-open grid bin `[atInt k, atInt (k + 1))`.
Unlike `Quantization.Uniform.encode` (nearest-point rounding with midpoint ties broken upward),
floor binning has no tie rule: every `t` strictly inside `[atInt k, atInt (k + 1))` maps to `k`,
the right boundary `atInt (k + 1)` starts bin `k + 1`, and negative offsets round toward `-∞`. -/

/-- Half-open floor bin index `⌊(t - origin) / step⌋` for `t ∈ [atInt k, atInt (k + 1))`. -/
noncomputable def floorIndex (g : PosTickGrid ℝ) (t : ℝ) : ℤ :=
  ⌊(t - g.origin) / g.step⌋

/-- Left endpoint of the floor bin containing `t`. -/
noncomputable def floorTime (g : PosTickGrid ℝ) (t : ℝ) : ℝ :=
  g.atInt (g.floorIndex t)

/-- Nonnegative offset `t - floorTime t ∈ [0, step)` inside the floor bin. -/
noncomputable def floorOffset (g : PosTickGrid ℝ) (t : ℝ) : ℝ :=
  t - g.floorTime t

/-- Exact integer tick index when `t` lies on the grid, and `none` otherwise. -/
noncomputable def exactIndex? (g : PosTickGrid ℝ) (t : ℝ) : Option ℤ :=
  open scoped Classical in
  if g.floorTime t = t then some (g.floorIndex t) else none

/-! ### Integer Euclidean-division discretization

Computable floor-bin discretization on integer epoch coordinates (`ℤ`) via Euclidean division
(`Int.ediv` / `Int.emod`). Since `0 < step`, `Int.ediv` assigns each integer `t` to the unique
half-open bin `[atInt k, atInt (k + 1))` with remainder `Int.emod (t - origin) step ∈ [0, step)`. -/

/-- Euclidean floor-bin index `Int.ediv (t - origin) step` on integer coordinates. -/
def edivIndex (g : PosTickGrid ℤ) (t : ℤ) : ℤ :=
  Int.ediv (t - g.origin) g.step

/-- Left endpoint of the integer Euclidean bin containing `t`. -/
def edivTime (g : PosTickGrid ℤ) (t : ℤ) : ℤ :=
  g.atInt (g.edivIndex t)

/-- Nonnegative remainder `Int.emod (t - origin) step ∈ [0, step)` inside the integer bin. -/
def edivOffset (g : PosTickGrid ℤ) (t : ℤ) : ℤ :=
  Int.emod (t - g.origin) g.step

/-- Computable exact integer tick index when `step ∣ (t - origin)`, and `none` otherwise. -/
def edivExactIndex? (g : PosTickGrid ℤ) (t : ℤ) : Option ℤ :=
  if g.edivOffset t = 0 then some (g.edivIndex t) else none

end PosTickGrid

/-- Reindex a series along `idx : Fin m → Fin n`, preserving observation order for the
selected indices (including slices, sparse subsampling, reorderings, and repeated picks). -/
def reindex {m n : ℕ} {Time Value : Type*} (s : Series n Time Value) (idx : Fin m → Fin n) :
    Series m Time Value :=
  ⟨fun i => s.get (idx i)⟩

namespace PosTickGrid

variable {n : ℕ} {Value : Type*}

/-- Discretize a real-timestamped series to floor bin indices without coalescing collisions
or reordering observations. -/
noncomputable def discretizeRealIndex (g : PosTickGrid ℝ) (s : Series n ℝ Value) :
    Series n ℤ Value :=
  s.mapTime g.floorIndex

/-- Snap real timestamps to their floor-bin left endpoints without coalescing collisions
or reordering observations. -/
noncomputable def discretizeRealTime (g : PosTickGrid ℝ) (s : Series n ℝ Value) :
    Series n ℝ Value :=
  s.mapTime g.floorTime

/-- Discretize an integer-timestamped series to Euclidean bin indices without coalescing
collisions or reordering observations. -/
def discretizeIntIndex (g : PosTickGrid ℤ) (s : Series n ℤ Value) : Series n ℤ Value :=
  s.mapTime g.edivIndex

/-- Snap integer timestamps to their Euclidean-bin left endpoints without coalescing
collisions or reordering observations. -/
def discretizeIntTime (g : PosTickGrid ℤ) (s : Series n ℤ Value) : Series n ℤ Value :=
  s.mapTime g.edivTime

end PosTickGrid

end Silmaril.Data.TimeSeries.Grid
