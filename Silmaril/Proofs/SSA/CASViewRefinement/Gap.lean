module

public import Silmaril.Proofs.SSA.CASViewRefinement.Examples

/-! A separating continuation on an arbitrary gapped input to Neel Krishnaswami's
physical machine. The second location publishes the timestamp in the gap. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV Examples CASOutcomes

private def reader : RA.View ℕ := RA.View.pt 1 1 ⊔ RA.View.pt 0 1

private def raised : RA.View ℕ := reader ⊔ RA.View.pt 0 2

private def gap : Hist ℕ :=
  (Hist.one 1 Nat.zero_lt_one (.num 0, reader)).add 3 (by decide) (.num 1, RA.View.pt 0 3)

private def signal : Hist ℕ := Hist.one 1 Nat.zero_lt_one (.num 0, raised)

private def filled : Hist ℕ := gap.add 2 (by decide) (.num 0, raised)

private def initial : Mem ℕ := (FMap.single 1 ⟨signal⟩ : Mem ℕ).insert 0 ⟨gap⟩

private def written : Mem ℕ := initial.insert 0 ⟨filled⟩

private noncomputable def cont := discard 1 (.num 5) (.num 5) (test (0 : ℕ))

private theorem fin : Tree.FinSupp ℕ cont := finite_discard (finite_test 0)

private theorem at_gap : initial.val 0 = some ⟨gap⟩ := FMap.val_insert_self ..
private theorem at_signal : initial.val 1 = some ⟨signal⟩ := by
  simp [initial]

private theorem at_filled : written.val 0 = some ⟨filled⟩ := FMap.val_insert_self ..
private theorem still_signal : written.val 1 = some ⟨signal⟩ := by
  simp [written, at_signal]

private theorem floor_zero : reader.ts 0 = 1 := by
  simp [reader, RA.View.sup_ts, RA.View.pt_ts_ne]

private theorem floor_one : reader.ts 1 = 1 := by
  simp [reader, RA.View.sup_ts, RA.View.pt_ts_ne]

private theorem raised_zero : raised.ts 0 = 2 := by
  simp [raised, RA.View.sup_ts, floor_zero]

private theorem gap_first : gap.firstTs = 1 := by
  rw [gap, Hist.firstTs_add _ _ (by simp), Hist.firstTs_one]

private theorem gap_last : gap.lastTs = 3 := by
  unfold gap
  exact Hist.lastTs_add _ _ (by simp)

private theorem hole : gap.msg 2 = none := by
  simp [gap, Hist.add_msg, Hist.one_msg]

private theorem at_zero {t : ℕ} {P : RA.View ℕ} (hr : gap.msg t = some (.num 0, P)) :
    t = 1 ∧ P = reader := by
  by_cases e : t = 3
  · subst t
    simp [gap] at hr
  · by_cases f : t = 1
    · subst t
      simp [gap, Hist.add_msg] at hr
      exact ⟨rfl, hr.symm⟩
    · simp [gap, Hist.add_msg, Hist.one_msg, e, f] at hr

private theorem new_view : Atomic.casVw 0 reader (.num 0, reader) 1 = raised := by
  unfold Atomic.casVw
  rw [RA.View.sup_eq_left le_rfl]
  rfl

private theorem success : Step 0 (.num 0) (.num 0) reader initial (.inr .unit) raised written := by
  have hr : gap.Reads (reader.ts 0) 1 (.num 0, reader) :=
    ⟨by simp [gap, Hist.add_msg], .inl floor_zero.le⟩
  have st := take_success (y := .num 0) at_gap (gap_first.trans floor_zero.symm).le hr hole rfl
  rw [new_view] at st
  exact st

variable {m n : Mem ℕ} {V W : RA.View ℕ} {b : Val ℕ ⊕ PUnit.{1}}

/-- The signal never matches 5. Reading it acquires at least clock 2 at address 0. -/
private theorem signal_step (e : m.val 1 = some ⟨signal⟩)
    (hs : Step 1 (.num 5) (.num 5) V m b W n) : n = m ∧ raised ≤ W := by
  obtain ⟨_, step, mem, sub, _⟩ := hs
  obtain ⟨seen, _, t, f, hr, choice⟩ := Atomic.cas_mem e step mem sub
  have last : signal.lastTs ≤ V.ts 1 := by simpa [signal] using seen
  have hf := (hr.eq_last last).2
  simp only [signal, Hist.last_one] at hf
  subst f
  rcases choice with ⟨_, _, rfl, rfl⟩ | ⟨bad, _⟩
  · exact ⟨rfl, RA.View.le_sup_right _ _⟩
  · cases bad

private theorem cont_safe {h : Hist ℕ} (e : m.val 0 = some ⟨h⟩) (s : m.val 1 = some ⟨signal⟩)
    (seen : h.firstTs ≤ 2) (hv : reader ≤ V) : ¬ RPoolFaults (Atomic.mach ℕ) (start cont V) m := by
  apply prefix_safe (finite_test 0) s (by simpa [signal, floor_one] using hv 1)
  intro b U q hs
  obtain ⟨rfl, above⟩ := signal_step s hs
  exact test_safe e (seen.trans (raised_zero.ge.trans (above 0)))

private theorem pref_safe :
    ¬ RPoolFaults (Atomic.mach ℕ) (start (discard 0 (.num 0) (.num 0) cont) reader) initial := by
  apply prefix_safe fin at_gap (gap_first.trans floor_zero.symm).le
  rintro b U q ⟨_, hs, mem, sub, _⟩
  obtain ⟨_, _, t, ⟨x, P⟩, hr, fail | win⟩ := Atomic.cas_mem at_gap hs mem sub
  · obtain ⟨_, _, rfl, rfl⟩ := fail
    exact cont_safe at_gap at_signal (by rw [gap_first]; decide) (RA.View.le_sup_left _ _)
  · obtain ⟨rfl, _, _, rfl, rfl⟩ := win
    obtain ⟨rfl, rfl⟩ := at_zero hr.1
    rw [new_view]
    have low : filled.firstTs ≤ 2 := Hist.firstTs_le (by simp [filled])
    exact cont_safe at_filled still_signal low (RA.View.le_sup_left _ _)

private theorem after_success :
    RPoolExitsV (Atomic.mach ℕ) (start cont raised) written ∅ (.inl (.num 0)) raised written := by
  have hs : Step 1 (.num 5) (.num 5) raised written (.inl (.num 0)) raised written := by
    apply (mismatch_iff still_signal).mpr
    refine ⟨?_, by simp, rfl, 1, raised, ?_, (RA.View.sup_eq_left le_rfl).symm⟩
    · simp [signal, raised, RA.View.sup_ts, floor_one]
    · exact ⟨by simp [signal], .inr (by simp [signal])⟩
  have ht : Step 0 (.num 5) (.num 6) raised written (.inl (.num 0)) raised written := by
    apply (mismatch_iff at_filled).mpr
    have hr : filled.Reads (raised.ts 0) 2 (.num 0, raised) :=
      ⟨by simp [filled], .inl raised_zero.le⟩
    exact ⟨(Hist.firstTs_le hr.ne_none).trans raised_zero.ge, by simp, rfl, 2, raised, hr,
      (RA.View.sup_eq_left le_rfl).symm⟩
  exact (discard_exits_iff (finite_test 0)).mpr ⟨_, _, _, hs, test_exit ht⟩

private theorem direct_excludes {B : Finset ℕ}
    (run : RPoolExitsV (Atomic.mach ℕ) (start cont reader) initial B (.inl (.num 0)) W n) :
    False := by
  obtain ⟨_, _, _, hs, ht⟩ := (discard_exits_iff (finite_test 0)).mp run
  obtain ⟨rfl, above⟩ := signal_step at_signal hs
  obtain ⟨_, _, _, t, _, hr, _⟩ := (mismatch_iff at_gap).mp (test_step ht)
  have t_eq := (at_zero hr.1).1
  have floor := above 0
  have readable := hr.2
  rw [gap_last, t_eq] at readable
  rw [raised_zero] at floor
  omega

/-- A gapped input refutes erased inclusion even though the last value differs
from the expected one. Both pools are safe. A successful same-value write
enables an extra mismatch reply in the continuation. -/
theorem gap_separates :
    let r := discard 1 (.num 5) (.num 5) (test (0 : ℕ))
    ∃ V m W n h, m.val 0 = some ⟨h⟩ ∧ ¬ h.Chain ∧ h.lastVal ≠ .num 0 ∧
      CASOutcomes.Step 0 (.num 0) (.num 0) V m (.inr .unit) W n ∧
      RPoolExitsV (Atomic.mach ℕ) (start r W) n ∅ (.inl (.num 0)) W n ∧
      let c := start (discard 0 (.num 0) (.num 0) r) V
      let d := start r V
      ¬ RPoolFaults (Atomic.mach ℕ) c m ∧ ¬ RPoolFaults (Atomic.mach ℕ) d m ∧
      RPoolExitsV (Atomic.mach ℕ) c m ∅ (.inl (.num 0)) W n ∧
      (¬ ∃ B Z p, RPoolExitsV (Atomic.mach ℕ) d m B (.inl (.num 0)) Z p) ∧
      ¬ Pool.OutLe (observed c m) (observed d m) := by
  have hx := (discard_exits_iff fin).mpr ⟨_, _, _, success, after_success⟩
  refine ⟨reader, initial, raised, written, gap, at_gap, ?_, ?_, success, after_success, pref_safe,
    cont_safe at_gap at_signal (by rw [gap_first]; decide) le_rfl, hx, ?_, ?_⟩
  · exact fun hc => hc 2 (by rw [gap_first]; decide) (by rw [gap_last]; decide) hole
  · rw [gap, Hist.lastVal_add _ _ _ (by simp)]
    simp
  · rintro ⟨_, _, _, run⟩
    exact direct_excludes run
  · intro le
    obtain ⟨_, _, _, run⟩ := reply_of_le le hx
    exact direct_excludes run

end SSA.CASViewRefinement.Proofs
