module

public import Silmaril.Proofs.SSA.RADKL.Boundary
import Mathlib.Tactic.NormNum

/-! Losing the interval start can lose an operational CAS success. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Boundary Nom Machine

private theorem update : CanUpdate (pair 1) := by
  refine ⟨old, by simp [pair], rfl, le_rfl, 1, by norm_num [old, Msg.time], ?_⟩
  simp [pair, recent]

private theorem blocked : ¬ CanUpdate (pair 0) := by
  rintro ⟨m, hit, v, _, t, lt, free⟩
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hit
  rcases hit with rfl | rfl
  · have := free (recent 0) (by simp [pair])
    norm_num [recent, old, Msg.time] at this
    exact not_le_of_gt lt this
  · cases v

private theorem same_history {h : RA.WStore ℕ Bool} {c : Tick 1}
    (r : Represents c (pair 1) old.view h) : Represents c (pair 0) old.view h := by
  have hm := valid_pair 0 le_rfl (by norm_num)
  refine ⟨hm, hm.causal old (by simp [pair]), ?_, r.reader, ?_⟩
  · simpa [Ranks, pair, recent, Msg.time] using r.ranks
  · intro i
    obtain ⟨H, key, data⟩ := r.cells i
    refine ⟨H, key, ?_⟩
    simpa [History, pair, recent, Msg.time] using data

private theorem compact : rank (pair 1) 0 0 = 0 ∧ rank (pair 1) 0 2 = 1 := by
  classical
  have lo : ((pair 1).filter fun m => m.loc = 0 ∧ m.time < 0) = ∅ := by
    ext m
    simp only [Finset.mem_filter, pair, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, _, lt⟩ <;> norm_num [old, recent, Msg.time] at lt
  have hi : ((pair 1).filter fun m => m.loc = 0 ∧ m.time < 2) = {old} := by
    ext m
    simp only [Finset.mem_filter, pair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, _, lt⟩
      · rfl
      · exact (lt_irrefl _ lt).elim
    · rintro rfl; exact ⟨.inl rfl, rfl, by norm_num [old, Msg.time]⟩
  simp [rank, lo, hi]

private theorem cannot {h : RA.WStore ℕ Bool} (rep : Represents (rank (pair 1)) (pair 1) old.view h)
    {B l} (run : (raW ℕ Bool).Exits probe h B true l) : False := by
  obtain ⟨_, _, _, _, st, tail, _⟩ := exits_node run
  obtain ⟨_, v, s, hit, sub, _, _, rfl⟩ := (Step.of_sub st).node_inv
  have eq := ((raW ℕ Bool).exits_ret_iff.mp tail).2.1
  obtain ⟨_, _, _, _, _, _, _, key, ⟨U, H, t, b, M, _, rfl, _, msg, cases'⟩, _⟩ :=
    RA.relStep_mem s hit sub
  rcases cases' with ⟨_, no, _⟩ | ⟨rfl, vacant, _⟩
  · cases eq.trans no
  obtain ⟨K, key', hist⟩ := rep.cells 0
  cases key'.symm.trans key
  obtain ⟨m, hm, _, time, val, _⟩ := (hist _ _ _).mp msg
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · have t0 : t = 0 := time.symm.trans compact.1
    have occupied := (hist 1 true _).mpr ⟨recent 1, by simp [pair], rfl, compact.2, rfl, rfl⟩
    rw [t0] at vacant
    cases vacant.symm.trans occupied
  · cases val

theorem interval_boundary :
    CanUpdate (pair 1) ∧ ¬ CanUpdate (pair 0) ∧
    ∃ h, Represents (rank (pair 1)) (pair 1) old.view h ∧
      Represents (rank (pair 1)) (pair 0) old.view h ∧
      ¬ ∃ B l, (raW ℕ Bool).Exits probe h B true l := by
  have hm := valid_pair 1 (by norm_num) (by norm_num)
  obtain ⟨h, rep⟩ := represents_exists hm (hm.causal old (by simp [pair])) (ranks_rank _)
  exact ⟨update, blocked, h, rep, same_history rep, fun ⟨_, _, run⟩ => cannot rep run⟩

end SSA.RADKL.Proofs
