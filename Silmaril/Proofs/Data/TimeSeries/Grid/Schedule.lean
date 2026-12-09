module

public import Silmaril.Data.TimeSeries.Grid.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

public section

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Grid

namespace Silmaril.Proofs.Data.TimeSeries.Grid

section TickGrid

variable {T T₁ T₂ : Type*}

theorem atNat_succ [AddMonoid T] (g : TickGrid T) (k : ℕ) :
    g.atNat (k + 1) = g.atNat k + g.step := by
  simp [TickGrid.atNat, succ_nsmul, add_assoc]

theorem atInt_add [AddCommGroup T] (g : TickGrid T) (a b : ℤ) :
    g.atInt (a + b) = g.atInt a + b • g.step := by
  simp [TickGrid.atInt, add_zsmul, add_assoc]

theorem atNat_eq_atInt [AddCommGroup T] (g : TickGrid T) (k : ℕ) :
    g.atNat k = g.atInt (k : ℤ) := by
  simp [TickGrid.atNat, TickGrid.atInt]

theorem atNat_real (g : TickGrid ℝ) (k : ℕ) :
    g.atNat k = g.origin + (k : ℝ) * g.step := by
  simp [TickGrid.atNat]

theorem atInt_real (g : TickGrid ℝ) (k : ℤ) :
    g.atInt k = g.origin + (k : ℝ) * g.step := by
  simp [TickGrid.atInt]

theorem schedule_real_eq_uniformTimes (g : TickGrid ℝ) (n : ℕ) :
    g.schedule n = Operations.uniformTimes g.origin g.step n := by
  funext i
  simp [TickGrid.schedule, TickGrid.atNat, Operations.uniformTimes]

theorem atNat_int (g : TickGrid ℤ) (k : ℕ) :
    g.atNat k = g.origin + (k : ℤ) * g.step := by
  simp [TickGrid.atNat]

theorem atInt_int (g : TickGrid ℤ) (k : ℤ) :
    g.atInt k = g.origin + k * g.step := by
  simp [TickGrid.atInt]

theorem map_addMonoidHom_atNat [AddMonoid T₁] [AddMonoid T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) (k : ℕ) :
    (g.map f).atNat k = f (g.atNat k) := by
  simp [TickGrid.map, TickGrid.atNat, map_add, map_nsmul]

theorem map_addMonoidHom_atInt [AddCommGroup T₁] [AddCommGroup T₂]
    (f : T₁ →+ T₂) (g : TickGrid T₁) (k : ℤ) :
    (g.map f).atInt k = f (g.atInt k) := by
  simp [TickGrid.map, TickGrid.atInt, map_add, map_zsmul]

theorem shiftNat_atNat [AddMonoid T] (g : TickGrid T) (k₀ k : ℕ) :
    (g.shiftNat k₀).atNat k = g.atNat (k₀ + k) := by
  simp [TickGrid.shiftNat, TickGrid.atNat, add_nsmul, add_assoc]

theorem forwardDiff_schedule [AddCommGroup T] (g : TickGrid T) {n : ℕ} (i : Fin (n - 1)) :
    Operations.forwardDiff (g.schedule n) i = g.step := by
  simp only [Operations.forwardDiff, TickGrid.schedule, Operations.segmentLeft,
    Operations.segmentRight]
  rw [atNat_succ, add_sub_cancel_left]

theorem forwardDiff_select [AddCommGroup T] (g : TickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : Monotone ticks) (i : Fin (m - 1)) :
    Operations.forwardDiff (g.select ticks) i =
      (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) • g.step := by
  have hle : ticks (Operations.segmentLeft i) ≤ ticks (Operations.segmentRight i) :=
    ht (show Operations.segmentLeft i ≤ Operations.segmentRight i by
      simp [Operations.segmentLeft, Operations.segmentRight])
  have hsplit : ticks (Operations.segmentRight i) =
      ticks (Operations.segmentLeft i) +
        (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) :=
    (Nat.add_sub_of_le hle).symm
  simp only [Operations.forwardDiff, TickGrid.select, TickGrid.atNat]
  conv_lhs => rw [hsplit, add_nsmul, ← add_assoc]
  exact add_sub_cancel_left _ _

theorem forwardDiff_selectInt [AddCommGroup T] (g : TickGrid T) {m : ℕ} (ticks : Fin m → ℤ)
    (i : Fin (m - 1)) :
    Operations.forwardDiff (g.selectInt ticks) i =
      (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) • g.step := by
  simp only [Operations.forwardDiff, TickGrid.selectInt, TickGrid.atInt]
  rw [sub_zsmul]
  abel

end TickGrid

section PosTickGridOrder

variable {T : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]

private theorem nsmul_strictMono_pos {step : T} (hstep : 0 < step) :
    StrictMono (fun k : ℕ => k • step) := by
  intro a b hab
  dsimp only
  have hsplit : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
  rw [hsplit, add_nsmul]
  exact lt_add_of_pos_right _ (nsmul_pos hstep (Nat.sub_ne_zero_of_lt hab))

private theorem zsmul_strictMono_pos {step : T} (hstep : 0 < step) :
    StrictMono (fun k : ℤ => k • step) := by
  intro a b hab
  dsimp only
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hsplit : b = a + (b - a) := by abel
  rw [hsplit, add_zsmul]
  exact lt_add_of_pos_right _ (zsmul_pos hstep hpos)

theorem strictMono_atNat (g : PosTickGrid T) : StrictMono g.atNat := by
  intro a b hab
  exact add_lt_add_right (nsmul_strictMono_pos g.step_pos hab) g.origin

theorem strictMono_atInt (g : PosTickGrid T) : StrictMono g.atInt := by
  intro a b hab
  exact add_lt_add_right (zsmul_strictMono_pos g.step_pos hab) g.origin

theorem strictMono_select_iff (g : PosTickGrid T) {m : ℕ} (ticks : Fin m → ℕ) :
    StrictMono (g.select ticks) ↔ StrictMono ticks := by
  constructor
  · intro h i j hij
    exact (strictMono_atNat g).lt_iff_lt.mp (h hij)
  · intro h i j hij
    exact strictMono_atNat g (h hij)

theorem strictMono_selectInt_iff (g : PosTickGrid T) {m : ℕ} (ticks : Fin m → ℤ) :
    StrictMono (g.selectInt ticks) ↔ StrictMono ticks := by
  constructor
  · intro h i j hij
    exact (strictMono_atInt g).lt_iff_lt.mp (h hij)
  · intro h i j hij
    exact strictMono_atInt g (h hij)

theorem isContiguousTicks_strictMono {m : ℕ} {ticks : Fin m → ℕ}
    (h : IsContiguousTicks ticks) : StrictMono ticks := by
  cases m with
  | zero => intro i; exact i.elim0
  | succ k =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hi := h i
    change ticks i.succ = ticks i.castSucc + 1 at hi
    omega

theorem isContiguousTicks_iff_eq_add {k : ℕ} (ticks : Fin (k + 1) → ℕ) :
    IsContiguousTicks ticks ↔ ∀ i : Fin (k + 1), ticks i = ticks 0 + i.val := by
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hj := h j
      change ticks j.succ = ticks j.castSucc + 1 at hj
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  · intro h i
    have hL := h (Operations.segmentLeft i)
    have hR := h (Operations.segmentRight i)
    simp only [Operations.segmentLeft, Operations.segmentRight] at hL hR ⊢
    omega

theorem forwardDiff_select_eq_step_iff (g : PosTickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : StrictMono ticks) :
    (∀ i, Operations.forwardDiff (g.select ticks) i = g.step) ↔ IsContiguousTicks ticks := by
  constructor
  · intro h i
    have hdiff := forwardDiff_select g.toTickGrid ht.monotone i
    have heq : (ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i)) • g.step =
        (1 : ℕ) • g.step := by
      rw [one_nsmul, ← hdiff, h i]
    have hsub : ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i) = 1 :=
      (nsmul_strictMono_pos g.step_pos).injective heq
    have hlt : ticks (Operations.segmentLeft i) < ticks (Operations.segmentRight i) :=
      ht (show Operations.segmentLeft i < Operations.segmentRight i by
        simp [Operations.segmentLeft, Operations.segmentRight])
    omega
  · intro h i
    rw [forwardDiff_select g.toTickGrid ht.monotone i, h i, Nat.add_sub_cancel_left, one_nsmul]

theorem step_lt_forwardDiff_select (g : PosTickGrid T) {m : ℕ} {ticks : Fin m → ℕ}
    (ht : StrictMono ticks) {i : Fin (m - 1)}
    (hgap : ticks (Operations.segmentLeft i) + 1 < ticks (Operations.segmentRight i)) :
    g.step < Operations.forwardDiff (g.select ticks) i := by
  rw [forwardDiff_select g.toTickGrid ht.monotone i]
  have h1 : 1 < ticks (Operations.segmentRight i) - ticks (Operations.segmentLeft i) := by omega
  simpa only [one_nsmul] using nsmul_strictMono_pos g.step_pos h1

end PosTickGridOrder

section Gaps

variable {T : Type*}

theorem forwardDiff_ofGaps [AddCommGroup T] (start : T) {k : ℕ} (gaps : Fin k → T) (i : Fin k) :
    Operations.forwardDiff (ofGaps start gaps) i = gaps i := by
  change ofGaps start gaps i.succ - ofGaps start gaps i.castSucc = gaps i
  change (ofGaps start gaps i.castSucc + gaps i) - ofGaps start gaps i.castSucc = gaps i
  exact add_sub_cancel_left _ _

theorem ofGaps_forwardDiff [AddCommGroup T] {k : ℕ} (times : Fin (k + 1) → T) :
    ofGaps (times 0) (Operations.forwardDiff times) = times := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change ofGaps (times 0) (Operations.forwardDiff times) j.castSucc +
      Operations.forwardDiff times j = times j.succ
    rw [ih]
    change times j.castSucc + (times j.succ - times j.castSucc) = times j.succ
    exact add_sub_cancel _ _

theorem ofGaps_const_eq_schedule [AddMonoid T] (g : TickGrid T) (k : ℕ) :
    ofGaps g.origin (fun _ : Fin k => g.step) = g.schedule (k + 1) := by
  funext i
  induction i using Fin.induction with
  | zero => simp [ofGaps, TickGrid.schedule, TickGrid.atNat]
  | succ j ih =>
    change ofGaps g.origin (fun _ => g.step) j.castSucc + g.step = g.atNat (j.val + 1)
    rw [ih]
    exact (atNat_succ g j.val).symm

theorem strictMono_iff_adjacent [LinearOrder T] {n : ℕ} (times : Fin n → T) :
    StrictMono times ↔
      ∀ i : Fin (n - 1), times (Operations.segmentLeft i) < times (Operations.segmentRight i) := by
  cases n with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _ i; exact i.elim0
  | succ k =>
    rw [Fin.strictMono_iff_lt_succ]
    rfl

theorem strictMono_ofGaps_iff [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (start : T) {k : ℕ} (gaps : Fin k → T) :
    StrictMono (ofGaps start gaps) ↔ ∀ i, 0 < gaps i := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h i
    have hi := h i
    change ofGaps start gaps i.castSucc < ofGaps start gaps i.castSucc + gaps i at hi
    exact (lt_add_iff_pos_right _).mp hi
  · intro h i
    change ofGaps start gaps i.castSucc < ofGaps start gaps i.castSucc + gaps i
    exact lt_add_of_pos_right _ (h i)

theorem StrictSchedule.ofTimes?_eq_some_iff [LinearOrder T] [DecidableLT T] {n : ℕ}
    (times : Fin n → T) (s : StrictSchedule n T) :
    StrictSchedule.ofTimes? times = some s ↔ s.times = times := by
  unfold StrictSchedule.ofTimes?
  split_ifs with h
  · constructor
    · intro hs
      cases hs
      rfl
    · intro hs
      cases s
      simp only at hs
      subst hs
      rfl
  · constructor
    · intro hs; cases hs
    · intro hs
      subst hs
      exact False.elim (h ((strictMono_iff_adjacent s.times).mp s.strictMono))

theorem StrictSchedule.ofTimes?_isSome_iff [LinearOrder T] [DecidableLT T] {n : ℕ}
    (times : Fin n → T) :
    (StrictSchedule.ofTimes? times).isSome ↔ StrictMono times := by
  rw [strictMono_iff_adjacent]
  unfold StrictSchedule.ofTimes?
  split_ifs with h <;> simp [h]

theorem GapSchedule.ofStartGaps?_eq_some_iff [Zero T] [LT T] [DecidableLT T] {k : ℕ}
    (start : T) (gaps : Fin k → T) (s : GapSchedule k T) :
    GapSchedule.ofStartGaps? start gaps = some s ↔ s.start = start ∧ s.gaps = gaps := by
  unfold GapSchedule.ofStartGaps?
  split_ifs with h
  · constructor
    · intro hs
      cases hs
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · constructor
    · intro hs; cases hs
    · rintro ⟨rfl, rfl⟩
      exact False.elim (h s.gaps_pos)

theorem GapSchedule.toGapSchedule_toStrictSchedule
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] {k : ℕ} (s : GapSchedule k T) :
    s.toStrictSchedule.toGapSchedule = s := by
  cases s with
  | mk start gaps gaps_pos =>
    simp only [GapSchedule.toStrictSchedule, StrictSchedule.toGapSchedule, GapSchedule.toTimes]
    congr 1
    funext i
    exact forwardDiff_ofGaps start gaps i

theorem StrictSchedule.toStrictSchedule_toGapSchedule
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] {k : ℕ} (s : StrictSchedule (k + 1) T) :
    s.toGapSchedule.toStrictSchedule = s := by
  cases s with
  | mk times strictMono =>
    simp only [StrictSchedule.toGapSchedule, GapSchedule.toStrictSchedule, GapSchedule.toTimes]
    congr 1
    exact ofGaps_forwardDiff times

theorem GapSchedule.ofTimes?_eq_some_iff
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T] {k : ℕ}
    (times : Fin (k + 1) → T) (s : GapSchedule k T) :
    GapSchedule.ofTimes? times = some s ↔ s.toTimes = times := by
  unfold GapSchedule.ofTimes?
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨st, hst, rfl⟩
    have htimes := (StrictSchedule.ofTimes?_eq_some_iff times st).mp hst
    have hrt := congrArg StrictSchedule.times (StrictSchedule.toStrictSchedule_toGapSchedule st)
    simpa [GapSchedule.toStrictSchedule, htimes] using hrt
  · intro htimes
    refine ⟨s.toStrictSchedule, ?_, GapSchedule.toGapSchedule_toStrictSchedule s⟩
    exact (StrictSchedule.ofTimes?_eq_some_iff times s.toStrictSchedule).mpr htimes

theorem GapSchedule.ofTimes?_isSome_iff
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [DecidableLT T] {k : ℕ}
    (times : Fin (k + 1) → T) :
    (GapSchedule.ofTimes? times).isSome ↔ StrictMono times := by
  simp [GapSchedule.ofTimes?, StrictSchedule.ofTimes?_isSome_iff]

theorem PosTickGrid.selectGapSchedule_toTimes
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (g : PosTickGrid T) {k : ℕ} (ticks : Fin (k + 1) → ℕ) (ht : StrictMono ticks) :
    (g.selectGapSchedule ticks ht).toTimes = g.select ticks := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change (g.selectGapSchedule ticks ht).toTimes j.castSucc +
      (ticks j.succ - ticks j.castSucc) • g.step = g.atNat (ticks j.succ)
    rw [ih]
    have hle : ticks j.castSucc ≤ ticks j.succ := (ht (Fin.castSucc_lt_succ (i := j))).le
    have hsplit : ticks j.succ = ticks j.castSucc + (ticks j.succ - ticks j.castSucc) :=
      (Nat.add_sub_of_le hle).symm
    simp only [TickGrid.select, TickGrid.atNat]
    conv_rhs => rw [hsplit, add_nsmul]
    rw [add_assoc]

end Gaps

section Series

variable {m n : ℕ} {T Value : Type*}

theorem expandSeries_sampleUniform (g : TickGrid ℝ) (n : ℕ) (f : ℝ → Value) :
    g.expandSeries (Operations.sampleUniform g.origin g.step n f) =
      Series.sample (g.schedule n) f := by
  simp only [TickGrid.expandSeries, Series.sample, Operations.sampleUniform,
    schedule_real_eq_uniformTimes]

theorem reindex_expandSeries_slice [AddMonoid T] (g : TickGrid T) {offset : ℕ}
    (h : offset + m ≤ n) (values : Fin n → Value) :
    reindex (g.expandSeries values) (sliceIndex offset h) =
      (g.shiftNat offset).expandSeries (values ∘ sliceIndex offset h) := by
  apply congrArg Series.mk
  funext i
  change Observation.mk (g.atNat (offset + i.val)) (values (sliceIndex offset h i)) =
    Observation.mk ((g.shiftNat offset).atNat i.val) (values (sliceIndex offset h i))
  rw [shiftNat_atNat]

end Series

end Silmaril.Proofs.Data.TimeSeries.Grid
