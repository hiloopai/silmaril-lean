module

public import Silmaril.SSA.RAMovingFrame.Defs

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

omit [DecidableEq A] [Infinite A] in
private theorem behindRename (π : FinPerm A) (h : Behind C U U') :
    Behind (rename π C) (π • U) (π • U') := by
  exact fun y => h (π⁻¹ y)

omit [Infinite A] in
private theorem msgInv (π : FinPerm A) {t : ℕ} {b : V} (e : (π • H).msg t = some (b, U)) :
    H.msg t = some (π⁻¹ • b, π⁻¹ • U) := by
  rw [Hist.smul_msg] at e
  exact (eq_inv_smul_iff.mpr e)

private theorem historyRename (π : FinPerm A) (h : History C x H K) :
    History (rename π C) (π x) (π • H) (π • K) := by
  have time : (rename π C).time (π x) = C.time x := by simp [rename]
  have free {t} (e : (π • H).msg t = none) : H.msg t = none := by
    rw [Hist.smul_msg] at e
    exact eq_inv_smul_iff.mpr e
  constructor
  · intro t b U e
    obtain ⟨U', k, hu⟩ := h.hit (msgInv π e)
    refine ⟨π • U', ?_, by simpa using behindRename π hu⟩
    rw [time, Hist.smul_msg, k]
    simp
  · intro t e; rw [time, Hist.smul_msg, h.vacant (free e)]; rfl
  · intro t e; rw [time, h.succ t (free e)]
  · intro t b U e
    obtain ⟨s, v, M, k, sub, hu⟩ := h.cover (msgInv π e)
    refine ⟨s, π • v, π • M, by rw [Hist.smul_msg, k]; rfl, ?_, by simpa using behindRename π hu⟩
    intro y hy
    have hz : π⁻¹ y ∈ supp (π⁻¹ • b) := supp_smul_subset (π := π) (by simpa using hy)
    rcases Finset.mem_insert.mp (sub hz) with eq | he
    · rw [← eq, FinPerm.apply_inv_self]; exact Finset.mem_insert_self ..
    · apply Finset.mem_insert_of_mem
      rw [supp_smul, FinPerm.mem_map]
      exact he

/-- Simultaneous permutation of keys, values and views transports the log comparison. -/
theorem tracks_rename (π : FinPerm A) (e : Tracks C w u) :
    Tracks (rename π C) (π • w) (π • u) := by
  intro y
  rw [Store.smul_val, Store.smul_val]
  have p := e (π⁻¹ y)
  generalize w.val (π⁻¹ y) = a at *
  generalize u.val (π⁻¹ y) = b at *
  cases p with
  | absent plain => exact .absent plain
  | view plain le => exact .view plain (behindRename π le)
  | hist h =>
    have pair := historyRename π h
    rw [FinPerm.apply_inv_self] at pair
    exact .hist pair

end Silmaril.Proofs.SSA.RAMovingFrame
