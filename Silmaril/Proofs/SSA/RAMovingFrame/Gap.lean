module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Frames

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

variable {v b : V} {n : ℕ}

omit [Infinite A] in
private theorem unchanged (bound : U.ts x ≤ n) : Behind (gap x n) U U := by
  intro y
  by_cases eq : y = x
  · subst y; simp [gap, Nat.not_lt.mpr bound]
  · simp [gap, eq]

omit [Infinite A] in
private theorem changed (m : ℕ) (le : m ≤ n + 2) :
    Behind (gap x n) (U.set x (n + 1)) (U.set x m) := by
  intro y
  by_cases eq : y = x
  · subst y; simpa [gap] using le
  · simp [View.set_ts, gap, eq]

private theorem insertHistory (bound : ∀ t, H.msg t ≠ none → t ≤ n)
    (views : ∀ t v M, H.msg t = some (v, M) → M.ts x ≤ n)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    History (gap x n) x (H.add (n + 1) (v, U.set x (n + 1)))
      ((H.add (n + 1) (b, U.set x (n + 1))).add (n + 2) (v, U.set x (n + 2))) := by
  have free {t : ℕ} (ht : n < t) : H.msg t = none := by
    by_contra ne
    have := bound t ne
    omega
  constructor
  · intro t z M msg
    by_cases eq : t = n + 1
    · subst t
      simp only [Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at msg
      obtain ⟨rfl, rfl⟩ := msg
      exact ⟨_, by simp [gap], changed _ le_rfl⟩
    rw [Hist.add_msg_ne _ _ eq] at msg
    have small := bound t (by rw [msg]; exact Option.some_ne_none _)
    refine ⟨M, ?_, unchanged (views _ _ _ msg)⟩
    simpa [gap, Nat.not_lt.mpr small, Hist.add_msg, eq, show t ≠ n + 2 by omega] using msg
  · intro t m
    have ne : t ≠ n + 1 := by rintro rfl; simp at m
    rw [Hist.add_msg_ne _ _ ne] at m
    by_cases gt : n < t
    · simp [gap, gt, Hist.add_msg, show t ≠ n by omega, ne, free (show n < t + 1 by omega)]
    · simp [gap, gt, Hist.add_msg, ne, show t ≠ n + 2 by omega, m]
  · intro t m
    have ne : t ≠ n := by rintro rfl; simp at m
    simp only [gap, true_and]
    split <;> split <;> omega
  · intro s z M msg
    by_cases eq : s = n + 2
    · subst s
      simp only [Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at msg
      obtain ⟨rfl, rfl⟩ := msg
      exact ⟨n + 1, v, _, by simp, Finset.subset_insert _ _, changed _ le_rfl⟩
    rw [Hist.add_msg_ne _ _ eq] at msg
    by_cases eq' : s = n + 1
    · subst s
      simp only [Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at msg
      obtain ⟨rfl, rfl⟩ := msg
      exact ⟨n + 1, v, _, by simp, names, changed _ (by omega)⟩
    rw [Hist.add_msg_ne _ _ eq'] at msg
    exact ⟨s, z, M, by rwa [Hist.add_msg_ne _ _ eq'], Finset.subset_insert _ _,
      unchanged (views _ _ _ msg)⟩

/-- Expand one write into two legal writes. The omitted slot is protected by the
short log's message at n + 1. Every older view, including those in messages, fits. -/
theorem expand_write (wf : WF w) (cur : Appends w τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (step : Out τ x (writeF x v) w () w') :
    ∃ n u₁ u₂, Out τ x (writeF x b) w () u₁ ∧ Out τ x (writeF x v) u₁ () u₂ ∧
      Tracks (gap x n) w' u₂ ∧ ∀ H, w.val x = some (.hist H) → ∀ t, H.msg t ≠ none → t ≤ n := by
  obtain ⟨ne, _, _, _, _, a, k, ⟨U, H, t, rfl, rfl, lt, free, rfl, rfl⟩, rfl⟩ := step
  obtain ⟨_, _, a', k', last⟩ := cur
  cases a.symm.trans a'
  cases k.symm.trans k'
  cases t with
  | zero => omega
  | succ n =>
    have bound : ∀ t, H.msg t ≠ none → t ≤ n := fun t m => Nat.lt_succ_iff.mp (last _ lt free t m)
    have views : ∀ y c M, w.val y = some c → c.HasView M → M.ts x ≤ n :=
      fun y c M key v => bound _ (wf y c M key v x H k)
    have free' : H.msg (n + 2) = none := by
      by_contra h
      have := bound _ h
      omega
    let T := U.set x (n + 1)
    let K := H.add (n + 1) (b, T)
    let u₁ := (w.put x (some (.hist K))).put τ (some (.view T))
    have a₁ : u₁.val τ = some (.view T) := Store.put_val_self ..
    have k₁ : u₁.val x = some (.hist K) := by simp [u₁, Store.put_val, ne.symm]
    have next : T.set x (n + 2) = U.set x (n + 2) := by
      apply View.ext_ts
      funext y
      by_cases e : y = x <;> simp [View.set_ts, T, e]
    refine ⟨n, u₁, _, ⟨ne, _, _, _, _, a, k, ⟨U, H, n + 1, rfl, rfl, lt, free, rfl, rfl⟩, rfl⟩,
      ⟨ne, _, _, _, _, a₁, k₁, ⟨T, K, n + 2, rfl, rfl, by simp [T], ?_, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
    · simp [K, Hist.add_msg, free']
    · rw [next]
      intro y
      by_cases eq : y = τ
      · subst y
        rw [Store.put_val_self, Store.put_val_self]
        exact .view (by simp [gap, ne]) (changed _ le_rfl)
      rw [Store.put_val_ne _ _ eq, Store.put_val_ne _ _ eq]
      by_cases eq' : y = x
      · subst y
        rw [Store.put_val_self, Store.put_val_self]
        exact .hist (insertHistory bound (fun t v M m => views _ _ M k ⟨t, v, m⟩) names)
      simp only [u₁, Store.put_val_ne _ _ eq', Store.put_val_ne _ _ eq]
      exact cells_same (by simp [gap, eq']) (fun c M key v => unchanged (views _ c M key v))
    · intro K eq
      cases k.symm.trans eq
      exact bound

end Silmaril.Proofs.SSA.RAMovingFrame
