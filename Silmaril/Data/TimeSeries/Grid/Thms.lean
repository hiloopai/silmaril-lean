module

public import Silmaril.Data.TimeSeries.Grid.Defs
public import Mathlib.Algebra.Group.Hom.Defs

import Silmaril.Proofs.Data.TimeSeries.Grid.Schedule
import Silmaril.Proofs.Data.TimeSeries.Grid.Discretize

/-!
# Laws for regular tick grids, gap schedules, discretization, and series reindexing

Relates complete uniform schedules to sparse tick selections and positive-gap schedules,
characterizes real floor-bin and integer Euclidean-division discretization (including
negative offsets, bin boundaries, exact on-grid recovery, and `ℤ → ℝ` coercion compatibility),
and establishes order- and collision-preserving laws for `Series` expansion, reindexing,
and discretization.
-/

public section

namespace Silmaril.Data.TimeSeries.Grid

/-! ### General tick schedules and Real/Int specializations -/

namespace TickGrid

variable {T T₁ T₂ : Type*}

@[simp] theorem atNat_zero [AddMonoid T] (g : TickGrid T) : g.atNat 0 = g.origin := by
  simp [atNat]

theorem atNat_succ [AddMonoid T] (g : TickGrid T) (k : ℕ) :
    g.atNat (k + 1) = g.atNat k + g.step :=
  Proofs.Data.TimeSeries.Grid.atNat_succ g k

@[simp] theorem atInt_zero [AddCommGroup T] (g : TickGrid T) : g.atInt 0 = g.origin := by
  simp [atInt]

theorem atInt_add [AddCommGroup T] (g : TickGrid T) (a b : ℤ) :
    g.atInt (a + b) = g.atInt a + b • g.step :=
  Proofs.Data.TimeSeries.Grid.atInt_add g a b

theorem atNat_eq_atInt [AddCommGroup T] (g : TickGrid T) (k : ℕ) :
    g.atNat k = g.atInt (k : ℤ) :=
  Proofs.Data.TimeSeries.Grid.atNat_eq_atInt g k

theorem atNat_real (g : TickGrid ℝ) (k : ℕ) :
    g.atNat k = g.origin + (k : ℝ) * g.step :=
  Proofs.Data.TimeSeries.Grid.atNat_real g k

theorem atInt_real (g : TickGrid ℝ) (k : ℤ) :
    g.atInt k = g.origin + (k : ℝ) * g.step :=
  Proofs.Data.TimeSeries.Grid.atInt_real g k

/-- On `ℝ`, a complete natural-index schedule agrees with `Operations.uniformTimes`. -/
theorem schedule_real_eq_uniformTimes (g : TickGrid ℝ) (n : ℕ) :
    g.schedule n = Operations.uniformTimes g.origin g.step n :=
  Proofs.Data.TimeSeries.Grid.schedule_real_eq_uniformTimes g n

theorem atNat_int (g : TickGrid ℤ) (k : ℕ) :
    g.atNat k = g.origin + (k : ℤ) * g.step :=
  Proofs.Data.TimeSeries.Grid.atNat_int g k

theorem atInt_int (g : TickGrid ℤ) (k : ℤ) :
    g.atInt k = g.origin + k * g.step :=
  Proofs.Data.TimeSeries.Grid.atInt_int g k

/-- Additive monoid homomorphisms (such as integer unit conversions or `ℤ → ℝ`) transport
natural-indexed tick grids directly. -/
theorem map_addMonoidHom_atNat [AddMonoid T₁] [AddMonoid T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) (k : ℕ) :
    (g.map f).atNat k = f (g.atNat k) :=
  Proofs.Data.TimeSeries.Grid.map_addMonoidHom_atNat f g k

theorem map_addMonoidHom_atInt [AddCommGroup T₁] [AddCommGroup T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) (k : ℤ) :
    (g.map f).atInt k = f (g.atInt k) :=
  Proofs.Data.TimeSeries.Grid.map_addMonoidHom_atInt f g k

theorem map_addMonoidHom_schedule [AddMonoid T₁] [AddMonoid T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) (n : ℕ) :
    (g.map f).schedule n = f ∘ g.schedule n := by
  funext i; exact map_addMonoidHom_atNat f g i.val

theorem map_addMonoidHom_select [AddMonoid T₁] [AddMonoid T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) {m : ℕ} (ticks : Fin m → ℕ) :
    (g.map f).select ticks = f ∘ g.select ticks := by
  funext i; exact map_addMonoidHom_atNat f g (ticks i)

theorem shiftNat_atNat [AddMonoid T] (g : TickGrid T) (k₀ k : ℕ) :
    (g.shiftNat k₀).atNat k = g.atNat (k₀ + k) :=
  Proofs.Data.TimeSeries.Grid.shiftNat_atNat g k₀ k

/-- Every adjacent difference of a complete schedule equals the grid step. -/
@[simp] theorem forwardDiff_schedule [AddCommGroup T] (g : TickGrid T) {n : ℕ}
    (i : Fin (n - 1)) :
    Operations.forwardDiff (g.schedule n) i = g.step :=
  Proofs.Data.TimeSeries.Grid.forwardDiff_schedule g i

/-- For a nondecreasing natural tick selection, each adjacent time difference is the tick gap
times `g.step`. -/
theorem forwardDiff_select [AddCommGroup T] (g : TickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : Monotone ticks) (i : Fin (m - 1)) :
    Operations.forwardDiff (g.select ticks) i =
      (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) • g.step :=
  Proofs.Data.TimeSeries.Grid.forwardDiff_select g ht i

/-- For any integer tick selection, each adjacent time difference is the signed tick gap
times `g.step`. -/
theorem forwardDiff_selectInt [AddCommGroup T] (g : TickGrid T) {m : ℕ} (ticks : Fin m → ℤ)
    (i : Fin (m - 1)) :
    Operations.forwardDiff (g.selectInt ticks) i =
      (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) • g.step :=
  Proofs.Data.TimeSeries.Grid.forwardDiff_selectInt g ticks i

end TickGrid

/-! ### Contiguous complete schedules versus sparse selections -/

theorem isContiguousTicks_empty (ticks : Fin 0 → ℕ) : IsContiguousTicks ticks :=
  fun i => i.elim0

theorem isContiguousTicks_singleton (ticks : Fin 1 → ℕ) : IsContiguousTicks ticks :=
  fun i => i.elim0

theorem isContiguousTicks_id (n : ℕ) : IsContiguousTicks (fun i : Fin n => i.val) :=
  fun _ => rfl

theorem isContiguousTicks_slice (offset : ℕ) {m n : ℕ} (h : offset + m ≤ n) :
    IsContiguousTicks (fun i : Fin m => (sliceIndex offset h i).val) :=
  fun i => by simp [sliceIndex, Operations.segmentLeft, Operations.segmentRight, Nat.add_assoc]

theorem IsContiguousTicks.strictMono {m : ℕ} {ticks : Fin m → ℕ} (h : IsContiguousTicks ticks) :
    StrictMono ticks :=
  Proofs.Data.TimeSeries.Grid.isContiguousTicks_strictMono h

/-- A nonempty natural tick selection is contiguous iff it runs consecutively from `ticks 0`. -/
theorem isContiguousTicks_iff_eq_add {k : ℕ} (ticks : Fin (k + 1) → ℕ) :
    IsContiguousTicks ticks ↔ ∀ i : Fin (k + 1), ticks i = ticks 0 + i.val :=
  Proofs.Data.TimeSeries.Grid.isContiguousTicks_iff_eq_add ticks

namespace PosTickGrid

variable {T : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]

theorem strictMono_atNat (g : PosTickGrid T) : StrictMono g.atNat :=
  Proofs.Data.TimeSeries.Grid.strictMono_atNat g

theorem strictMono_atInt (g : PosTickGrid T) : StrictMono g.atInt :=
  Proofs.Data.TimeSeries.Grid.strictMono_atInt g

theorem strictMono_schedule (g : PosTickGrid T) (n : ℕ) : StrictMono (g.schedule n) :=
  (g.toStrictSchedule n).strictMono

theorem strictMono_select_iff (g : PosTickGrid T) {m : ℕ} (ticks : Fin m → ℕ) :
    StrictMono (g.select ticks) ↔ StrictMono ticks :=
  Proofs.Data.TimeSeries.Grid.strictMono_select_iff g ticks

theorem strictMono_selectInt_iff (g : PosTickGrid T) {m : ℕ} (ticks : Fin m → ℤ) :
    StrictMono (g.selectInt ticks) ↔ StrictMono ticks :=
  Proofs.Data.TimeSeries.Grid.strictMono_selectInt_iff g ticks

/-- Among strictly increasing tick selections (including empty and singleton selections),
every adjacent gap equals the base step iff the selection is contiguous. -/
theorem forwardDiff_select_eq_step_iff (g : PosTickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : StrictMono ticks) :
    (∀ i, Operations.forwardDiff (g.select ticks) i = g.step) ↔ IsContiguousTicks ticks :=
  Proofs.Data.TimeSeries.Grid.forwardDiff_select_eq_step_iff g ht

/-- Skipping one or more ticks produces an irregular gap strictly larger than `g.step`. -/
theorem step_lt_forwardDiff_select (g : PosTickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : StrictMono ticks) {i : Fin (m - 1)}
    (hgap : ticks (Operations.segmentLeft i) + 1 < ticks (Operations.segmentRight i)) :
    g.step < Operations.forwardDiff (g.select ticks) i :=
  Proofs.Data.TimeSeries.Grid.step_lt_forwardDiff_select g ht hgap

end PosTickGrid

/-! ### Explicit strictly ordered timestamps and initial timestamp plus positive gaps -/

section Gaps

variable {T : Type*}

@[simp] theorem ofGaps_zero [AddMonoid T] (start : T) {k : ℕ} (gaps : Fin k → T) :
    ofGaps start gaps 0 = start := rfl

@[simp] theorem ofGaps_succ [AddMonoid T] (start : T) {k : ℕ} (gaps : Fin k → T) (i : Fin k) :
    ofGaps start gaps i.succ = ofGaps start gaps i.castSucc + gaps i := rfl

@[simp] theorem forwardDiff_ofGaps [AddCommGroup T] (start : T) {k : ℕ} (gaps : Fin k → T)
    (i : Fin k) :
    Operations.forwardDiff (ofGaps start gaps) i = gaps i :=
  Proofs.Data.TimeSeries.Grid.forwardDiff_ofGaps start gaps i

/-- Any nonempty timestamp vector is reconstructed identically from its initial timestamp and
forward differences. -/
@[simp] theorem ofGaps_forwardDiff [AddCommGroup T] {k : ℕ} (times : Fin (k + 1) → T) :
    ofGaps (times 0) (Operations.forwardDiff times) = times :=
  Proofs.Data.TimeSeries.Grid.ofGaps_forwardDiff times

/-- A constant-gap schedule equals the complete uniform tick schedule. -/
theorem ofGaps_const_eq_schedule [AddMonoid T] (g : TickGrid T) (k : ℕ) :
    ofGaps g.origin (fun _ : Fin k => g.step) = g.schedule (k + 1) :=
  Proofs.Data.TimeSeries.Grid.ofGaps_const_eq_schedule g k

theorem strictMono_iff_adjacent [LinearOrder T] {n : ℕ} (times : Fin n → T) :
    StrictMono times ↔
      ∀ i : Fin (n - 1), times (Operations.segmentLeft i) < times (Operations.segmentRight i) :=
  Proofs.Data.TimeSeries.Grid.strictMono_iff_adjacent times

theorem strictMono_ofGaps_iff [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (start : T) {k : ℕ} (gaps : Fin k → T) :
    StrictMono (ofGaps start gaps) ↔ ∀ i, 0 < gaps i :=
  Proofs.Data.TimeSeries.Grid.strictMono_ofGaps_iff start gaps

theorem StrictSchedule.ofTimes?_eq_some_iff [LinearOrder T] [DecidableLT T] {n : ℕ}
    (times : Fin n → T) (s : StrictSchedule n T) :
    StrictSchedule.ofTimes? times = some s ↔ s.times = times :=
  Proofs.Data.TimeSeries.Grid.StrictSchedule.ofTimes?_eq_some_iff times s

theorem StrictSchedule.ofTimes?_isSome_iff [LinearOrder T] [DecidableLT T] {n : ℕ}
    (times : Fin n → T) :
    (StrictSchedule.ofTimes? times).isSome ↔ StrictMono times :=
  Proofs.Data.TimeSeries.Grid.StrictSchedule.ofTimes?_isSome_iff times

@[simp] theorem StrictSchedule.ofTimes?_times [LinearOrder T] [DecidableLT T] {n : ℕ}
    (s : StrictSchedule n T) :
    StrictSchedule.ofTimes? s.times = some s :=
  (StrictSchedule.ofTimes?_eq_some_iff s.times s).mpr rfl

theorem GapSchedule.ofStartGaps?_eq_some_iff [Zero T] [LT T] [DecidableLT T] {k : ℕ}
    (start : T) (gaps : Fin k → T) (s : GapSchedule k T) :
    GapSchedule.ofStartGaps? start gaps = some s ↔ s.start = start ∧ s.gaps = gaps :=
  Proofs.Data.TimeSeries.Grid.GapSchedule.ofStartGaps?_eq_some_iff start gaps s

@[simp] theorem GapSchedule.toGapSchedule_toStrictSchedule
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] {k : ℕ} (s : GapSchedule k T) :
    s.toStrictSchedule.toGapSchedule = s :=
  Proofs.Data.TimeSeries.Grid.GapSchedule.toGapSchedule_toStrictSchedule s

@[simp] theorem StrictSchedule.toStrictSchedule_toGapSchedule
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] {k : ℕ}
    (s : StrictSchedule (k + 1) T) :
    s.toGapSchedule.toStrictSchedule = s :=
  Proofs.Data.TimeSeries.Grid.StrictSchedule.toStrictSchedule_toGapSchedule s

theorem GapSchedule.ofTimes?_eq_some_iff
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T] {k : ℕ}
    (times : Fin (k + 1) → T) (s : GapSchedule k T) :
    GapSchedule.ofTimes? times = some s ↔ s.toTimes = times :=
  Proofs.Data.TimeSeries.Grid.GapSchedule.ofTimes?_eq_some_iff times s

theorem GapSchedule.ofTimes?_isSome_iff
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T] {k : ℕ}
    (times : Fin (k + 1) → T) :
    (GapSchedule.ofTimes? times).isSome ↔ StrictMono times :=
  Proofs.Data.TimeSeries.Grid.GapSchedule.ofTimes?_isSome_iff times

@[simp] theorem GapSchedule.ofTimes?_toTimes
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T] {k : ℕ}
    (s : GapSchedule k T) :
    GapSchedule.ofTimes? s.toTimes = some s :=
  (GapSchedule.ofTimes?_eq_some_iff s.toTimes s).mpr rfl

theorem PosTickGrid.toGapSchedule_toTimes [AddMonoid T] [LT T] (g : PosTickGrid T) (k : ℕ) :
    (g.toGapSchedule k).toTimes = g.schedule (k + 1) :=
  ofGaps_const_eq_schedule g.toTickGrid k

theorem PosTickGrid.selectGapSchedule_toTimes
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (g : PosTickGrid T) {k : ℕ} (ticks : Fin (k + 1) → ℕ) (ht : StrictMono ticks) :
    (g.selectGapSchedule ticks ht).toTimes = g.select ticks :=
  Proofs.Data.TimeSeries.Grid.PosTickGrid.selectGapSchedule_toTimes g ticks ht

end Gaps

/-! ### Real floor-bin discretization -/

namespace PosTickGrid

/-- Characterization of half-open floor bins: `floorIndex t = k` iff `t ∈ [atInt k, atInt (k + 1))`.
Left boundaries stay in bin `k`, right boundaries start bin `k + 1`, and negative values round
toward `-∞` rather than toward zero. -/
theorem floorIndex_eq_iff (g : PosTickGrid ℝ) (t : ℝ) (k : ℤ) :
    g.floorIndex t = k ↔ g.atInt k ≤ t ∧ t < g.atInt (k + 1) :=
  Proofs.Data.TimeSeries.Grid.floorIndex_eq_iff g t k

theorem floorTime_le (g : PosTickGrid ℝ) (t : ℝ) : g.floorTime t ≤ t :=
  Proofs.Data.TimeSeries.Grid.floorTime_le g t

theorem lt_atInt_floorIndex_succ (g : PosTickGrid ℝ) (t : ℝ) :
    t < g.atInt (g.floorIndex t + 1) :=
  Proofs.Data.TimeSeries.Grid.lt_atInt_floorIndex_succ g t

theorem lt_floorTime_add_step (g : PosTickGrid ℝ) (t : ℝ) : t < g.floorTime t + g.step :=
  Proofs.Data.TimeSeries.Grid.lt_floorTime_add_step g t

theorem floorOffset_nonneg (g : PosTickGrid ℝ) (t : ℝ) : 0 ≤ g.floorOffset t :=
  Proofs.Data.TimeSeries.Grid.floorOffset_nonneg g t

theorem floorOffset_lt_step (g : PosTickGrid ℝ) (t : ℝ) : g.floorOffset t < g.step :=
  Proofs.Data.TimeSeries.Grid.floorOffset_lt_step g t

@[simp] theorem floorTime_add_floorOffset (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorTime t + g.floorOffset t = t :=
  add_sub_cancel _ _

theorem abs_floorTime_sub_lt (g : PosTickGrid ℝ) (t : ℝ) : |g.floorTime t - t| < g.step :=
  Proofs.Data.TimeSeries.Grid.abs_floorTime_sub_lt g t

@[simp] theorem floorIndex_atInt (g : PosTickGrid ℝ) (k : ℤ) :
    g.floorIndex (g.atInt k) = k :=
  Proofs.Data.TimeSeries.Grid.floorIndex_atInt g k

@[simp] theorem floorIndex_atNat (g : PosTickGrid ℝ) (k : ℕ) :
    g.floorIndex (g.atNat k) = (k : ℤ) :=
  Proofs.Data.TimeSeries.Grid.floorIndex_atNat g k

@[simp] theorem floorTime_atInt (g : PosTickGrid ℝ) (k : ℤ) :
    g.floorTime (g.atInt k) = g.atInt k := by
  rw [floorTime, floorIndex_atInt]

@[simp] theorem floorTime_atNat (g : PosTickGrid ℝ) (k : ℕ) :
    g.floorTime (g.atNat k) = g.atNat k := by
  rw [floorTime, floorIndex_atNat, ← TickGrid.atNat_eq_atInt]

@[simp] theorem floorOffset_atInt (g : PosTickGrid ℝ) (k : ℤ) :
    g.floorOffset (g.atInt k) = 0 := by
  simp [floorOffset]

theorem floorTime_eq_self_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorTime t = t ↔ g.OnGrid t :=
  Proofs.Data.TimeSeries.Grid.floorTime_eq_self_iff g t

theorem floorOffset_eq_zero_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorOffset t = 0 ↔ g.OnGrid t :=
  Proofs.Data.TimeSeries.Grid.floorOffset_eq_zero_iff g t

theorem exactIndex?_eq_some_iff (g : PosTickGrid ℝ) (t : ℝ) (k : ℤ) :
    g.exactIndex? t = some k ↔ g.atInt k = t :=
  Proofs.Data.TimeSeries.Grid.exactIndex?_eq_some_iff g t k

theorem exactIndex?_eq_none_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.exactIndex? t = none ↔ ¬ g.OnGrid t :=
  Proofs.Data.TimeSeries.Grid.exactIndex?_eq_none_iff g t

/-- Floor binning places a cell midpoint in bin `k` because the bin is half-open
`[atInt k, atInt (k + 1))` (not a midpoint tie rule like `Quantization.Uniform.encode`). -/
theorem floorIndex_midpoint (g : PosTickGrid ℝ) (k : ℤ) :
    g.floorIndex (g.atInt k + g.step / 2) = k :=
  Proofs.Data.TimeSeries.Grid.floorIndex_midpoint g k

/-- Values in the first cell below the origin map to `-1`, not `0`. -/
theorem floorIndex_neg_unit (g : PosTickGrid ℝ) {t : ℝ}
    (hlo : g.origin - g.step ≤ t) (hhi : t < g.origin) :
    g.floorIndex t = -1 :=
  Proofs.Data.TimeSeries.Grid.floorIndex_neg_unit g hlo hhi

theorem floorIndex_add_zsmul (g : PosTickGrid ℝ) (t : ℝ) (m : ℤ) :
    g.floorIndex (t + m • g.step) = g.floorIndex t + m :=
  Proofs.Data.TimeSeries.Grid.floorIndex_add_zsmul g t m

theorem floorTime_add_zsmul (g : PosTickGrid ℝ) (t : ℝ) (m : ℤ) :
    g.floorTime (t + m • g.step) = g.floorTime t + m • g.step :=
  Proofs.Data.TimeSeries.Grid.floorTime_add_zsmul g t m

theorem floorIndex_mono (g : PosTickGrid ℝ) : Monotone g.floorIndex :=
  Proofs.Data.TimeSeries.Grid.floorIndex_mono g

theorem floorTime_mono (g : PosTickGrid ℝ) : Monotone g.floorTime :=
  Proofs.Data.TimeSeries.Grid.floorTime_mono g

@[simp] theorem floorTime_idempotent (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorTime (g.floorTime t) = g.floorTime t :=
  floorTime_atInt g (g.floorIndex t)

/-- At origin `0`, a `Quantization.Uniform` grid shares the same tick positions `u.decode`. -/
theorem ofUniform_atInt_zero (u : Quantization.Uniform) (k : ℤ) :
    (ofUniform u 0).atInt k = u.decode k :=
  Proofs.Data.TimeSeries.Grid.ofUniform_atInt_zero u k

/-! ### Integer Euclidean-division discretization and `ℤ → ℝ` coercion compatibility -/

@[simp] theorem edivTime_add_edivOffset (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivTime t + g.edivOffset t = t :=
  Proofs.Data.TimeSeries.Grid.edivTime_add_edivOffset g t

theorem edivOffset_nonneg (g : PosTickGrid ℤ) (t : ℤ) : 0 ≤ g.edivOffset t :=
  Proofs.Data.TimeSeries.Grid.edivOffset_nonneg g t

theorem edivOffset_lt_step (g : PosTickGrid ℤ) (t : ℤ) : g.edivOffset t < g.step :=
  Proofs.Data.TimeSeries.Grid.edivOffset_lt_step g t

/-- Characterization of integer Euclidean bins: `edivIndex t = k` iff `t ∈ [atInt k, atInt (k + 1))`. -/
theorem edivIndex_eq_iff (g : PosTickGrid ℤ) (t k : ℤ) :
    g.edivIndex t = k ↔ g.atInt k ≤ t ∧ t < g.atInt (k + 1) :=
  Proofs.Data.TimeSeries.Grid.edivIndex_eq_iff g t k

theorem edivTime_le (g : PosTickGrid ℤ) (t : ℤ) : g.edivTime t ≤ t :=
  Proofs.Data.TimeSeries.Grid.edivTime_le g t

theorem lt_edivTime_add_step (g : PosTickGrid ℤ) (t : ℤ) : t < g.edivTime t + g.step :=
  Proofs.Data.TimeSeries.Grid.lt_edivTime_add_step g t

@[simp] theorem edivIndex_atInt (g : PosTickGrid ℤ) (k : ℤ) :
    g.edivIndex (g.atInt k) = k :=
  Proofs.Data.TimeSeries.Grid.edivIndex_atInt g k

@[simp] theorem edivIndex_atNat (g : PosTickGrid ℤ) (k : ℕ) :
    g.edivIndex (g.atNat k) = (k : ℤ) :=
  Proofs.Data.TimeSeries.Grid.edivIndex_atNat g k

@[simp] theorem edivOffset_atInt (g : PosTickGrid ℤ) (k : ℤ) :
    g.edivOffset (g.atInt k) = 0 :=
  Proofs.Data.TimeSeries.Grid.edivOffset_atInt g k

@[simp] theorem edivTime_atInt (g : PosTickGrid ℤ) (k : ℤ) :
    g.edivTime (g.atInt k) = g.atInt k := by
  rw [edivTime, edivIndex_atInt]

theorem edivTime_eq_self_iff (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivTime t = t ↔ g.OnGrid t :=
  Proofs.Data.TimeSeries.Grid.edivTime_eq_self_iff g t

theorem edivExactIndex?_eq_some_iff (g : PosTickGrid ℤ) (t k : ℤ) :
    g.edivExactIndex? t = some k ↔ g.atInt k = t :=
  Proofs.Data.TimeSeries.Grid.edivExactIndex?_eq_some_iff g t k

theorem edivExactIndex?_eq_none_iff (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivExactIndex? t = none ↔ ¬ g.OnGrid t :=
  Proofs.Data.TimeSeries.Grid.edivExactIndex?_eq_none_iff g t

theorem edivIndex_neg_unit (g : PosTickGrid ℤ) {t : ℤ}
    (hlo : g.origin - g.step ≤ t) (hhi : t < g.origin) :
    g.edivIndex t = -1 :=
  Proofs.Data.TimeSeries.Grid.edivIndex_neg_unit g hlo hhi

theorem edivIndex_add_mul (g : PosTickGrid ℤ) (t m : ℤ) :
    g.edivIndex (t + m * g.step) = g.edivIndex t + m :=
  Proofs.Data.TimeSeries.Grid.edivIndex_add_mul g t m

theorem edivIndex_mono (g : PosTickGrid ℤ) : Monotone g.edivIndex :=
  Proofs.Data.TimeSeries.Grid.edivIndex_mono g

theorem edivTime_mono (g : PosTickGrid ℤ) : Monotone g.edivTime :=
  Proofs.Data.TimeSeries.Grid.edivTime_mono g

@[simp] theorem edivTime_idempotent (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivTime (g.edivTime t) = g.edivTime t :=
  edivTime_atInt g (g.edivIndex t)

theorem toReal_atInt (g : PosTickGrid ℤ) (k : ℤ) :
    g.toReal.atInt k = (g.atInt k : ℝ) :=
  Proofs.Data.TimeSeries.Grid.toReal_atInt g k

theorem toReal_atNat (g : PosTickGrid ℤ) (k : ℕ) :
    g.toReal.atNat k = (g.atNat k : ℝ) :=
  Proofs.Data.TimeSeries.Grid.toReal_atNat g k

theorem toReal_schedule (g : PosTickGrid ℤ) (n : ℕ) (i : Fin n) :
    g.toReal.schedule n i = (g.schedule n i : ℝ) :=
  toReal_atNat g i.val

/-- Integer Euclidean bin indexing agrees identically with real floor-bin indexing after coercion. -/
theorem toReal_floorIndex (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorIndex (t : ℝ) = g.edivIndex t :=
  Proofs.Data.TimeSeries.Grid.toReal_floorIndex g t

theorem toReal_floorTime (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorTime (t : ℝ) = (g.edivTime t : ℝ) :=
  Proofs.Data.TimeSeries.Grid.toReal_floorTime g t

theorem toReal_floorOffset (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorOffset (t : ℝ) = (g.edivOffset t : ℝ) :=
  Proofs.Data.TimeSeries.Grid.toReal_floorOffset g t

end PosTickGrid

/-! ### Series expansion, sampling, reindexing, and collision-preserving discretization -/

section SeriesLaws

variable {k m n p : ℕ} {T Time Time' Value Value' : Type*}

@[simp] theorem reindex_timestamps (s : Series n Time Value) (idx : Fin m → Fin n) :
    (reindex s idx).timestamps = s.timestamps ∘ idx := rfl

@[simp] theorem reindex_values (s : Series n Time Value) (idx : Fin m → Fin n) :
    (reindex s idx).values = s.values ∘ idx := rfl

@[simp] theorem reindex_id (s : Series n Time Value) : reindex s id = s := rfl

theorem reindex_reindex (s : Series n Time Value) (idx₁ : Fin m → Fin n) (idx₂ : Fin p → Fin m) :
    reindex (reindex s idx₁) idx₂ = reindex s (idx₁ ∘ idx₂) := rfl

theorem reindex_map (time : Time → Time') (value : Value → Value')
    (s : Series n Time Value) (idx : Fin m → Fin n) :
    reindex (s.map time value) idx = (reindex s idx).map time value := rfl

theorem reindex_addNoise [Add Value] (s : Series n Time Value) (noise : Fin n → Value)
    (idx : Fin m → Fin n) :
    reindex (s.addNoise noise) idx = (reindex s idx).addNoise (noise ∘ idx) := rfl

/-- Reindexing a sampled series evaluates the same function on the reindexed timestamps. -/
theorem reindex_sample (times : Fin n → ℝ) (f : ℝ → Value) (idx : Fin m → Fin n) :
    reindex (Series.sample times f) idx = Series.sample (times ∘ idx) f := rfl

/-- Expanding `Operations.sampleUniform` onto its real grid recovers `Series.sample`. -/
theorem TickGrid.expandSeries_sampleUniform (g : TickGrid ℝ) (n : ℕ) (f : ℝ → Value) :
    g.expandSeries (Operations.sampleUniform g.origin g.step n f) =
      Series.sample (g.schedule n) f :=
  Proofs.Data.TimeSeries.Grid.expandSeries_sampleUniform g n f

/-- Reindexing a complete expanded series produces the corresponding sparse tick expansion. -/
theorem TickGrid.reindex_expandSeries [AddMonoid T] (g : TickGrid T) (values : Fin n → Value)
    (idx : Fin m → Fin n) :
    reindex (g.expandSeries values) idx =
      g.expandSparseSeries (fun i => (idx i).val) (values ∘ idx) := rfl

/-- A contiguous slice of a complete expanded series equals the shifted grid's complete expansion. -/
theorem TickGrid.reindex_expandSeries_slice [AddMonoid T] (g : TickGrid T) {offset : ℕ}
    (h : offset + m ≤ n) (values : Fin n → Value) :
    reindex (g.expandSeries values) (sliceIndex offset h) =
      (g.shiftNat offset).expandSeries (values ∘ sliceIndex offset h) :=
  Proofs.Data.TimeSeries.Grid.reindex_expandSeries_slice g h values

theorem PosTickGrid.toGapSchedule_expandSeries [AddMonoid T] [LT T]
    (g : PosTickGrid T) (values : Fin (k + 1) → Value) :
    (g.toGapSchedule k).expandSeries values = g.expandSeries values := by
  simp only [GapSchedule.expandSeries, TickGrid.expandSeries, PosTickGrid.toGapSchedule_toTimes]

theorem PosTickGrid.selectGapSchedule_expandSeries
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (g : PosTickGrid T) (ticks : Fin (k + 1) → ℕ) (ht : StrictMono ticks)
    (values : Fin (k + 1) → Value) :
    (g.selectGapSchedule ticks ht).expandSeries values =
      g.expandSparseSeries ticks values := by
  simp only [GapSchedule.expandSeries, TickGrid.expandSparseSeries,
    PosTickGrid.selectGapSchedule_toTimes]

@[simp] theorem PosTickGrid.discretizeRealIndex_values (g : PosTickGrid ℝ)
    (s : Series n ℝ Value) : (g.discretizeRealIndex s).values = s.values := rfl

@[simp] theorem PosTickGrid.discretizeRealTime_values (g : PosTickGrid ℝ)
    (s : Series n ℝ Value) : (g.discretizeRealTime s).values = s.values := rfl

@[simp] theorem PosTickGrid.discretizeIntIndex_values (g : PosTickGrid ℤ)
    (s : Series n ℤ Value) : (g.discretizeIntIndex s).values = s.values := rfl

@[simp] theorem PosTickGrid.discretizeIntTime_values (g : PosTickGrid ℤ)
    (s : Series n ℤ Value) : (g.discretizeIntTime s).values = s.values := rfl

theorem PosTickGrid.discretizeRealIndex_mapTime_atInt (g : PosTickGrid ℝ)
    (s : Series n ℝ Value) :
    (g.discretizeRealIndex s).mapTime g.atInt = g.discretizeRealTime s := rfl

theorem PosTickGrid.discretizeIntIndex_mapTime_atInt (g : PosTickGrid ℤ)
    (s : Series n ℤ Value) :
    (g.discretizeIntIndex s).mapTime g.atInt = g.discretizeIntTime s := rfl

theorem PosTickGrid.discretizeRealTime_reindex (g : PosTickGrid ℝ)
    (s : Series n ℝ Value) (idx : Fin m → Fin n) :
    g.discretizeRealTime (reindex s idx) = reindex (g.discretizeRealTime s) idx := rfl

theorem PosTickGrid.discretizeIntTime_reindex (g : PosTickGrid ℤ)
    (s : Series n ℤ Value) (idx : Fin m → Fin n) :
    g.discretizeIntTime (reindex s idx) = reindex (g.discretizeIntTime s) idx := rfl

/-- Real floor discretization is the identity on any series whose timestamps already lie on `g`. -/
theorem PosTickGrid.discretizeRealTime_of_onGrid (g : PosTickGrid ℝ) (s : Series n ℝ Value)
    (h : ∀ i, g.OnGrid (s.timestamps i)) :
    g.discretizeRealTime s = s :=
  Proofs.Data.TimeSeries.Grid.discretizeRealTime_of_onGrid g s h

theorem PosTickGrid.discretizeRealTime_expandSeries (g : PosTickGrid ℝ)
    (values : Fin n → Value) :
    g.discretizeRealTime (g.expandSeries values) = g.expandSeries values :=
  g.discretizeRealTime_of_onGrid _ (fun i => ⟨(i.val : ℤ), (g.toTickGrid.atNat_eq_atInt i.val).symm⟩)

theorem PosTickGrid.discretizeRealTime_expandSparseSeries (g : PosTickGrid ℝ)
    (ticks : Fin m → ℕ) (values : Fin m → Value) :
    g.discretizeRealTime (g.expandSparseSeries ticks values) = g.expandSparseSeries ticks values :=
  g.discretizeRealTime_of_onGrid _
    (fun i => ⟨(ticks i : ℤ), (g.toTickGrid.atNat_eq_atInt (ticks i)).symm⟩)

/-- Integer Euclidean discretization is the identity on any series whose timestamps already lie on `g`. -/
theorem PosTickGrid.discretizeIntTime_of_onGrid (g : PosTickGrid ℤ) (s : Series n ℤ Value)
    (h : ∀ i, g.OnGrid (s.timestamps i)) :
    g.discretizeIntTime s = s :=
  Proofs.Data.TimeSeries.Grid.discretizeIntTime_of_onGrid g s h

theorem PosTickGrid.discretizeIntTime_expandSeries (g : PosTickGrid ℤ)
    (values : Fin n → Value) :
    g.discretizeIntTime (g.expandSeries values) = g.expandSeries values :=
  g.discretizeIntTime_of_onGrid _ (fun i => ⟨(i.val : ℤ), (g.toTickGrid.atNat_eq_atInt i.val).symm⟩)

theorem PosTickGrid.discretizeIntTime_expandSparseSeries (g : PosTickGrid ℤ)
    (ticks : Fin m → ℕ) (values : Fin m → Value) :
    g.discretizeIntTime (g.expandSparseSeries ticks values) = g.expandSparseSeries ticks values :=
  g.discretizeIntTime_of_onGrid _
    (fun i => ⟨(ticks i : ℤ), (g.toTickGrid.atNat_eq_atInt (ticks i)).symm⟩)

/-- Same-bin observations are retained at their original indices with colliding snapped
timestamps and unchanged values rather than silently coalesced. -/
theorem PosTickGrid.discretizeRealTime_collision (g : PosTickGrid ℝ) (s : Series n ℝ Value)
    {i j : Fin n} (hbin : g.floorIndex (s.timestamps i) = g.floorIndex (s.timestamps j)) :
    (g.discretizeRealTime s).timestamps i = (g.discretizeRealTime s).timestamps j ∧
      (g.discretizeRealTime s).values i = s.values i ∧
      (g.discretizeRealTime s).values j = s.values j :=
  Proofs.Data.TimeSeries.Grid.discretizeRealTime_collision g s hbin

theorem PosTickGrid.discretizeRealTime_forwardDiff_eq_zero_of_same_bin (g : PosTickGrid ℝ)
    (s : Series n ℝ Value) {i : Fin (n - 1)}
    (hbin : g.floorIndex (s.timestamps (Operations.segmentLeft i)) =
      g.floorIndex (s.timestamps (Operations.segmentRight i))) :
    Operations.forwardDiff (g.discretizeRealTime s).timestamps i = 0 :=
  sub_eq_zero.mpr (g.discretizeRealTime_collision s hbin).1.symm

theorem PosTickGrid.discretizeIntTime_collision (g : PosTickGrid ℤ) (s : Series n ℤ Value)
    {i j : Fin n} (hbin : g.edivIndex (s.timestamps i) = g.edivIndex (s.timestamps j)) :
    (g.discretizeIntTime s).timestamps i = (g.discretizeIntTime s).timestamps j ∧
      (g.discretizeIntTime s).values i = s.values i ∧
      (g.discretizeIntTime s).values j = s.values j :=
  Proofs.Data.TimeSeries.Grid.discretizeIntTime_collision g s hbin

theorem PosTickGrid.discretizeIntTime_forwardDiff_eq_zero_of_same_bin (g : PosTickGrid ℤ)
    (s : Series n ℤ Value) {i : Fin (n - 1)}
    (hbin : g.edivIndex (s.timestamps (Operations.segmentLeft i)) =
      g.edivIndex (s.timestamps (Operations.segmentRight i))) :
    Operations.forwardDiff (g.discretizeIntTime s).timestamps i = 0 :=
  sub_eq_zero.mpr (g.discretizeIntTime_collision s hbin).1.symm

theorem PosTickGrid.discretizeRealIndex_toReal (g : PosTickGrid ℤ) (s : Series n ℤ Value) :
    g.toReal.discretizeRealIndex (s.mapTime (Int.cast : ℤ → ℝ)) = g.discretizeIntIndex s :=
  Proofs.Data.TimeSeries.Grid.discretizeRealIndex_toReal g s

theorem PosTickGrid.discretizeRealTime_toReal (g : PosTickGrid ℤ) (s : Series n ℤ Value) :
    g.toReal.discretizeRealTime (s.mapTime (Int.cast : ℤ → ℝ)) =
      (g.discretizeIntTime s).mapTime (Int.cast : ℤ → ℝ) :=
  Proofs.Data.TimeSeries.Grid.discretizeRealTime_toReal g s

end SeriesLaws

end Silmaril.Data.TimeSeries.Grid
