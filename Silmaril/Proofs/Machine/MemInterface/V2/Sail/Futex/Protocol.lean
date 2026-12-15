module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs

open Silmaril.X86.MemoryModel.Tso (Mem)

variable {T : Type} [DecidableEq T] {m : Mem} {w v : Slots T} {a : Addr}
    {t u : T} {n k : Nat} {r : WaitResult} {x y : Word}

theorem wait_eq (h : Step m w (.wait t a x r) v) (eq : readWord m a = some x) :
    r = .pending ∧ v t = .pending a := by
  cases r with
  | mismatch =>
    obtain ⟨_, ⟨_, val, ne⟩, _⟩ := h
    exact (ne (Option.some.inj (val.symm.trans eq))).elim
  | pending =>
    rw [h.2.2]
    exact ⟨rfl, Function.update_self _ _ _⟩

theorem wait_ne (h : Step m w (.wait t a x r) v) (val : readWord m a = some y) (ne : y ≠ x) :
    r = .mismatch ∧ v = w ∧ v t = .idle := by
  cases r with
  | mismatch => exact ⟨rfl, h.2.2, h.2.2.symm ▸ h.1⟩
  | pending => exact (ne (Option.some.inj (val.symm.trans h.2.1))).elim

private theorem selection_exists (w : Slots T) (a : Addr) (n : Nat) :
    ∃ us, Selection w a n us := by
  induction n with
  | zero => exact ⟨∅, by simp, le_rfl, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨us, ok⟩ := ih
    by_cases hall : ∀ t, w t = .pending a → t ∈ us
    · exact ⟨us, ok.eligible, Nat.le_succ_of_le ok.bound, Or.inr hall⟩
    · have hn := ok.full.resolve_right hall
      push Not at hall
      obtain ⟨t, hw, ht⟩ := hall
      have size : (insert t us).card = n + 1 := by rw [Finset.card_insert_of_notMem ht, hn]
      refine ⟨insert t us, ?_, size.le, Or.inl size⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hw
      · exact ok.eligible u hu

theorem wake_possible (idle : w t = .idle) (m : Mem) (a : Addr) (n : Nat) :
    ∃ k v, Step m w (.wake t a n k) v := by
  obtain ⟨us, ok⟩ := selection_exists w a n
  exact ⟨us.card, select w a us, idle, us, ok, rfl, rfl⟩

theorem wake_count (h : Step m w (.wake t a n k) v) :
    k ≤ n ∧ ∃ us : Finset T, k = us.card ∧
      ∀ u, u ∈ us ↔ w u = .pending a ∧ v u = .selected a := by
  obtain ⟨_, us, ok, rfl, rfl⟩ := h
  refine ⟨ok.bound, us, rfl, fun u => ?_⟩
  by_cases hu : u ∈ us
  · simp [hu, select, ok.eligible u hu]
  · simp only [select, hu, ↓reduceIte, false_iff]
    rintro ⟨pending, ready⟩
    cases pending.symm.trans ready

theorem wake_frame (h : Step m w (.wake t a n k) v) (hu : w u ≠ .pending a) :
    v u = w u := by
  obtain ⟨_, us, ok, _, rfl⟩ := h
  have : u ∉ us := fun mem => hu (ok.eligible u mem)
  simp [select, this]

theorem wake_cover (h : Step m w (.wake t a n k) v) (hu : w u = .pending a)
    (pool : Finset T) (cover : ∀ i, w i = .pending a → i ∈ pool) (fits : pool.card ≤ n) :
    v u = .selected a := by
  obtain ⟨_, us, ok, _, rfl⟩ := h
  have mem : u ∈ us := by
    rcases ok.full with full | all
    · have sub : us ⊆ pool := fun i hi => cover i (ok.eligible i hi)
      rw [Finset.eq_of_subset_of_card_le sub (full ▸ fits)]
      exact cover u hu
    · exact all u hu
  simp [select, mem]

end Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs
