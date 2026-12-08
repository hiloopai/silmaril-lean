module

import Silmaril.Data.TimeSeries.Grid.Thms
import Silmaril.Data.TimeSeries.Operations.Thms
import Silmaril.Data.TimeSeries.Quantization.Thms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Kernel-checked examples for regular tick grids, gap schedules, and discretization -/

namespace Silmaril.Data.TimeSeries.Grid.Examples

open Silmaril.Data.TimeSeries

/-! ### 1. Complete uniform schedules, contiguous slices, and sparse subsampling -/

private noncomputable def realGrid : PosTickGrid ℝ := ⟨⟨1, 2⟩, by norm_num⟩

/-- Complete real schedules coincide with `Operations.uniformTimes` and `Operations.sampleUniform`. -/
example : realGrid.expandSeries (Operations.sampleUniform 1 2 4 (fun t : ℝ => 3 * t)) =
    Series.sample (realGrid.schedule 4) (fun t : ℝ => 3 * t) :=
  realGrid.toTickGrid.expandSeries_sampleUniform 4 (fun t : ℝ => 3 * t)

/-- A contiguous slice of a complete series equals the shifted grid's complete expansion. -/
example :
    reindex (realGrid.expandSeries ![(10 : ℤ), 20, 30, 40]) (sliceIndex 1 (m := 2) (by omega)) =
      (realGrid.shiftNat 1).expandSeries ![(20 : ℤ), 30] := by
  rw [TickGrid.reindex_expandSeries_slice]
  apply congrArg (Series.ofColumns _)
  funext i
  fin_cases i <;> rfl

/-- Nonconsecutive ticks `[0, 1, 4]` are strictly increasing but not contiguous;
the skipped ticks produce an irregular gap `6 > 2 = step`. -/
private def sparseTicks : Fin 3 → ℕ := ![0, 1, 4]

private theorem sparseTicks_strictMono : StrictMono sparseTicks := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> decide

example : ¬ IsContiguousTicks sparseTicks := by
  intro h
  have h1 := h ⟨1, by decide⟩
  simp [sparseTicks, Operations.segmentLeft, Operations.segmentRight] at h1

example : Operations.forwardDiff (realGrid.select sparseTicks) ⟨1, by decide⟩ = 6 := by
  rw [TickGrid.forwardDiff_select realGrid.toTickGrid sparseTicks_strictMono.monotone]
  norm_num [sparseTicks, Operations.segmentLeft, Operations.segmentRight, realGrid]

example : realGrid.step < Operations.forwardDiff (realGrid.select sparseTicks) ⟨1, by decide⟩ :=
  realGrid.step_lt_forwardDiff_select sparseTicks_strictMono (by
    decide : sparseTicks (Operations.segmentLeft ⟨1, by decide⟩) + 1 <
      sparseTicks (Operations.segmentRight ⟨1, by decide⟩))

/-- Empty and singleton selections are vacuously contiguous and satisfy the diff equivalence. -/
example : (∀ i, Operations.forwardDiff (realGrid.select (Fin.elim0 : Fin 0 → ℕ)) i = realGrid.step) ↔
    IsContiguousTicks (Fin.elim0 : Fin 0 → ℕ) :=
  realGrid.forwardDiff_select_eq_step_iff (fun i => i.elim0)

example : (∀ i, Operations.forwardDiff (realGrid.select (![5] : Fin 1 → ℕ)) i = realGrid.step) ↔
    IsContiguousTicks (![5] : Fin 1 → ℕ) :=
  realGrid.forwardDiff_select_eq_step_iff (by rw [Fin.strictMono_iff_lt_succ]; intro i; exact i.elim0)

/-! ### 2. Strictly ordered timestamps ↔ initial timestamp + positive gaps -/

/-- Checked conversion succeeds on strictly increasing integer timestamps and reconstructs them. -/
example : (GapSchedule.ofTimes? ![(10 : ℤ), 12, 18]).map GapSchedule.toTimes =
    some ![(10 : ℤ), 12, 18] := by
  have hstrict : StrictMono ![(10 : ℤ), 12, 18] := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> decide
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((GapSchedule.ofTimes?_isSome_iff _).mpr hstrict)
  rw [hs, Option.map_some, (GapSchedule.ofTimes?_eq_some_iff _ s).mp hs]

/-- Checked conversion rejects duplicate timestamps. -/
example : GapSchedule.ofTimes? ![(10 : ℤ), 10, 18] = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro s hs
  have hstrict : StrictMono ![(10 : ℤ), 10, 18] :=
    (GapSchedule.ofTimes?_isSome_iff _).mp (by simp [hs])
  have hlt : (10 : ℤ) < 10 := hstrict (show (0 : Fin 3) < 1 by decide)
  omega

/-- A sparse selection's `GapSchedule` reconstructs the exact sparse timestamps and series. -/
example :
    (realGrid.selectGapSchedule sparseTicks sparseTicks_strictMono).expandSeries ![(1 : ℤ), 2, 3] =
      realGrid.expandSparseSeries sparseTicks ![(1 : ℤ), 2, 3] :=
  realGrid.selectGapSchedule_expandSeries sparseTicks sparseTicks_strictMono ![(1 : ℤ), 2, 3]

/-! ### 3. Real floor bins vs nearest-point quantization (boundaries, midpoints, negatives) -/

private noncomputable def zeroOriginGrid : PosTickGrid ℝ :=
  PosTickGrid.ofUniform ⟨2, by norm_num⟩ 0

/-- Exact on-grid recovery at a negative tick `k = -2` (`t = -4`). -/
example : zeroOriginGrid.floorIndex (-4) = -2 ∧ zeroOriginGrid.exactIndex? (-4) = some (-2) := by
  have hat : zeroOriginGrid.atInt (-2) = -4 := by
    norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  refine ⟨?_, (zeroOriginGrid.exactIndex?_eq_some_iff (-4) (-2)).mpr hat⟩
  rw [← hat]
  exact zeroOriginGrid.floorIndex_atInt (-2)

/-- Half-open bin `[0, 2)`: left boundary `0` and midpoint `1` belong to bin `0`,
while right boundary `2` starts bin `1`. Contrast `Quantization.Uniform.encode` on the same
step `2`, which rounds midpoint `1` upward to `1`. -/
example : zeroOriginGrid.floorIndex 1 = 0 ∧
    (⟨2, by norm_num⟩ : Quantization.Uniform).encode 1 = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt] using
      zeroOriginGrid.floorIndex_midpoint 0
  · simpa using (⟨2, by norm_num⟩ : Quantization.Uniform).encode_midpoint 0

example : zeroOriginGrid.floorIndex 2 = 1 := by
  have hat : zeroOriginGrid.atInt 1 = 2 := by
    norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  rw [← hat]
  exact zeroOriginGrid.floorIndex_atInt 1

/-- Negative real values below the origin floor toward `-∞` (`-0.5` lands in bin `-1`,
snapped to `-2` with offset `1.5`, not truncated toward `0`). -/
example : zeroOriginGrid.floorIndex (-1 / 2) = -1 ∧
    zeroOriginGrid.floorTime (-1 / 2) = -2 ∧
    zeroOriginGrid.floorOffset (-1 / 2) = 3 / 2 := by
  have hidx : zeroOriginGrid.floorIndex (-1 / 2) = -1 :=
    zeroOriginGrid.floorIndex_neg_unit
      (by norm_num [zeroOriginGrid, PosTickGrid.ofUniform])
      (by norm_num [zeroOriginGrid, PosTickGrid.ofUniform])
  have ht : zeroOriginGrid.floorTime (-1 / 2) = -2 := by
    rw [PosTickGrid.floorTime, hidx]
    norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  refine ⟨hidx, ht, ?_⟩
  rw [PosTickGrid.floorOffset, ht]
  norm_num

/-! ### 4. Integer epoch grids via Euclidean division and `ℤ → ℝ` coercion compatibility -/

/-- Minute bins on signed integer epoch seconds (`origin = 0`, `step = 60`). -/
private def minuteEpochGrid : PosTickGrid ℤ := ⟨⟨0, 60⟩, by decide⟩

/-- Pre-epoch negative timestamp `-1`s falls in minute bin `-1` (`-60`s + `59`s offset)
and is not on the minute grid; `-60`s recovers exact index `-1`. -/
example : minuteEpochGrid.edivIndex (-1) = -1 ∧
    minuteEpochGrid.edivTime (-1) = -60 ∧
    minuteEpochGrid.edivOffset (-1) = 59 ∧
    minuteEpochGrid.edivExactIndex? (-1) = none ∧
    minuteEpochGrid.edivExactIndex? (-60) = some (-1) := by
  decide

/-- Coercing the integer epoch grid to `ℝ` yields identical bin indices and offsets. -/
example : minuteEpochGrid.toReal.floorIndex ((-1 : ℤ) : ℝ) = -1 ∧
    minuteEpochGrid.toReal.floorOffset ((-1 : ℤ) : ℝ) = (59 : ℝ) := by
  rw [minuteEpochGrid.toReal_floorIndex, minuteEpochGrid.toReal_floorOffset]
  constructor <;> norm_num [minuteEpochGrid, PosTickGrid.edivIndex, PosTickGrid.edivOffset]

/-- Additive homomorphisms transport integer epoch grids (e.g., seconds to milliseconds). -/
private def secToMillis : ℤ →+ ℤ where
  toFun s := s * 1000
  map_zero' := by decide
  map_add' a b := add_mul a b 1000

example : (minuteEpochGrid.toTickGrid.map secToMillis).atInt (-1) = -60000 := by
  rw [TickGrid.map_addMonoidHom_atInt]
  decide

/-! ### 5. Collision- and order-preserving Series discretization -/

/-- Two strictly ordered observations inside the same bin `[0, 2)` retain both entries
in original value order `[10, 20]` with equal snapped timestamps `0` and zero forward diff
(so `Operations.forwardSlope?` reports `none` instead of silently coalescing them). -/
private noncomputable def collidingRealSeries : Series 2 ℝ ℝ :=
  Series.ofColumns ![(1 / 5 : ℝ), (9 / 5 : ℝ)] ![(10 : ℝ), 20]

example :
    (zeroOriginGrid.discretizeRealTime collidingRealSeries).timestamps = ![(0 : ℝ), 0] ∧
    (zeroOriginGrid.discretizeRealTime collidingRealSeries).values = ![(10 : ℝ), 20] ∧
    Operations.forwardSlope?
      (zeroOriginGrid.discretizeRealTime collidingRealSeries).timestamps
      (zeroOriginGrid.discretizeRealTime collidingRealSeries).values 0 = none := by
  have h0 : zeroOriginGrid.floorIndex (1 / 5 : ℝ) = 0 := by
    rw [zeroOriginGrid.floorIndex_eq_iff]
    norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  have h1 : zeroOriginGrid.floorIndex (9 / 5 : ℝ) = 0 := by
    rw [zeroOriginGrid.floorIndex_eq_iff]
    norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  have hts : (zeroOriginGrid.discretizeRealTime collidingRealSeries).timestamps = ![(0 : ℝ), 0] := by
    funext i
    fin_cases i
    · change zeroOriginGrid.floorTime (1 / 5 : ℝ) = 0
      rw [PosTickGrid.floorTime, h0]
      norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
    · change zeroOriginGrid.floorTime (9 / 5 : ℝ) = 0
      rw [PosTickGrid.floorTime, h1]
      norm_num [zeroOriginGrid, PosTickGrid.ofUniform, TickGrid.atInt]
  refine ⟨hts, rfl, ?_⟩
  rw [Operations.forwardSlope?_eq_none_iff, hts]
  rfl

/-- Integer epoch series discretization preserves collisions and agrees with real discretization
after casting timestamps to `ℝ`. -/
private def collidingEpochSeries : Series 2 ℤ Int :=
  Series.ofColumns ![-1, -30] ![100, 200]

example :
    (minuteEpochGrid.discretizeIntIndex collidingEpochSeries).timestamps = ![-1, -1] ∧
    (minuteEpochGrid.discretizeIntIndex collidingEpochSeries).values = ![100, 200] ∧
    minuteEpochGrid.toReal.discretizeRealIndex
      (collidingEpochSeries.mapTime (Int.cast : ℤ → ℝ)) =
      minuteEpochGrid.discretizeIntIndex collidingEpochSeries := by
  refine ⟨?_, rfl, minuteEpochGrid.discretizeRealIndex_toReal collidingEpochSeries⟩
  funext i
  fin_cases i <;> decide

end Silmaril.Data.TimeSeries.Grid.Examples
