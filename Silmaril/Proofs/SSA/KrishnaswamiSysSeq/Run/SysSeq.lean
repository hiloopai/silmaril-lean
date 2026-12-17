module

public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Defs
import Mathlib.Tactic.Choose

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysSeq.lean
   Revision 25ea548207a0332595ca5f20451eb4aef9db2073. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Sys.Proofs

variable {St : Type*} {S : Sys St}

theorem Inf.near {s : St} (h : S.Inf s) : ∃ n, S.Near n s := by
  obtain ⟨s₁, s₂, hr, hm, hi⟩ := h.unfold
  clear h
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, s₂, hm, hi⟩
  | head ht _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, ht, hn⟩

theorem Inf.exists_seq {s : St} (h : S.Inf s) :
    ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ S.move (f j) true (f (j + 1)) := by
  -- the states of the sequence, each with its distance to the next marked move
  have hnext : ∀ p : {p : St × ℕ // S.Near p.2 p.1}, ∃ p' : {p : St × ℕ // S.Near p.2 p.1},
      S.tr p.1.1 p'.1.1 ∧ (p.1.2 = 0 → S.move p.1.1 true p'.1.1) ∧
        ∀ n, p.1.2 = n + 1 → p'.1.2 = n := by
    rintro ⟨⟨x, n⟩, hx⟩
    cases n with
    | zero =>
      obtain ⟨s₂, hm, hi⟩ := hx
      obtain ⟨m, hm'⟩ := Inf.near hi
      exact ⟨⟨(s₂, m), hm'⟩, Or.inr ⟨true, hm⟩, fun _ => hm, fun n e => by simp at e⟩
    | succ n =>
      obtain ⟨x', ht, hx'⟩ := hx
      exact ⟨⟨(x', n), hx'⟩, ht, fun e => by simp at e, fun m e => by
        simp only [Nat.add_right_cancel_iff] at e
        exact e⟩
  choose next hnext using hnext
  obtain ⟨n₀, hn₀⟩ := Inf.near h
  let g : ℕ → {p : St × ℕ // S.Near p.2 p.1} := fun i => next^[i] ⟨(s, n₀), hn₀⟩
  have hg : ∀ i, g (i + 1) = next (g i) := fun i => Function.iterate_succ_apply' next i _
  have hzero : ∀ n i, (g i).1.2 = n → (g (i + n)).1.2 = 0 := by
    intro n
    induction n with
    | zero => exact fun i e => e
    | succ n ih =>
      intro i e
      have h1 : (g (i + 1)).1.2 = n := by
        rw [hg]
        exact (hnext (g i)).2.2 n e
      have h2 := ih (i + 1) h1
      rwa [show i + 1 + n = i + (n + 1) by omega] at h2
  refine ⟨fun i => (g i).1.1, rfl, fun i => ?_, fun i => ?_⟩
  · show S.tr (g i).1.1 (g (i + 1)).1.1
    rw [hg]
    exact (hnext (g i)).1
  · refine ⟨i + (g i).1.2, Nat.le_add_right _ _, ?_⟩
    show S.move (g (i + (g i).1.2)).1.1 true (g (i + (g i).1.2 + 1)).1.1
    rw [hg]
    exact (hnext _).2.1 (hzero _ i rfl)

theorem Inf.of_seq {f : ℕ → St} (htr : ∀ i, S.tr (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ S.move (f j) true (f (j + 1))) (i : ℕ) : S.Inf (f i) := by
  have hreach : ∀ i k, S.Reach (f i) (f (i + k)) := by
    intro i k
    induction k with
    | zero => exact Reach.refl _
    | succ k ih => exact ih.tail (htr (i + k))
  refine ⟨fun x => ∃ i, x = f i, ⟨i, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hij, hj⟩ := hm i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨_, _, hreach i k, hj, i + k + 1, rfl⟩

end SSA.Sys.Proofs
