module

import Silmaril.SSA.StageBatch.Thms
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-batch».Heap
import all tests.ssa.«stage-batch».Delayed

/-! Independent tests of batching in Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageBatch.Example

open Nom SepAlg
open SSA.Pool.StageLink.Binding (D Y S M R)
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

private theorem no_step {s : ℕ} {B N : Finset ℕ} {l : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y} {ρ : C Y}
    (hs : BStep M Std.Fml.sem (cfg0 S Y) s B N l ρ) : False := by
  cases hs <;> contradiction

private theorem demand_label {B N : Finset ℕ} {l : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y}
    {b : Bool} {q : watch.Q} (h : watch.move wait B N l b q) :
    l = .cont 0 y emp none := by
  rcases h with ⟨bth, _⟩ | ⟨env, _⟩
  · cases bth with
    | out hs _ _ _ => exact (no_step hs).elim
    | own hs _ _ _ => exact (Finset.notMem_empty _ hs.mem_pool).elim
  · obtain ⟨_, _, _, _, _⟩ := q
    cases env with
    | env h _ _ _ =>
      rcases h.2.2.2.2 with ⟨_, eq⟩ | ⟨bad, _⟩
      · exact eq
      · cases bad
    | take _ ho _ _ _ => cases ho

private abbrev Z := Y ⊕ ℕ
private abbrev live (i : ℕ) : C Z := Cfg.one Tbl.nil 0 (Tree.ret (.inr i)) emp none
private abbrev pending (i : ℕ) : C Z := ((live i).dropThr 0).putOut 0 (.inr i) emp
private abbrev shut : gated.Q := ((cfg0 S Y, watch.part wait, wait), false)

private theorem cannot_move {i : ℕ} {σ : C Z} {d : Finset ℕ} {b : Bool}
    {v : Finset ℕ × C Z × gated.Q} (state : σ = live i ∨ σ = pending i)
    (hm : (sys M Std.Fml.sem gated).move (d, σ, shut) b v) : False := by
  cases hm with
  | @mk _ _ _ _ q' _ _ _ _ _ act mv _ _ =>
    obtain ⟨⟨ρ, p, q⟩, flag⟩ := q'
    obtain ⟨act, _, ok⟩ := act
    rcases act with ⟨th, _⟩ | ⟨l, cmp, env⟩
    · cases th with
      | thr _ hs =>
        cases hs with
        | mk step _ => exact no_step step
      | @resume _ _ _ _ t z r tk _ _ _ =>
        have ho := mv.cont_out
        cases z with
        | inr a =>
          rcases ok t a r tk rfl with bad | bad
          · cases bad
          · exact bad
        | inl a =>
          rcases state with rfl | rfl
          · cases ho
          · by_cases ht : t = 0
            · subst t
              simp [pending, Cfg.putOut] at ho
            · simp [pending, live, Cfg.putOut, Cfg.dropThr, Cfg.one, ht] at ho
    · cases env with
      | take _ ho _ _ _ => cases ho
      | env h _ _ _ =>
        rw [demand_label h] at cmp
        cases cmp with
        | cont _ _ _ no => exact no

private theorem stalled (i : ℕ) : ¬ (sys M Std.Fml.sem gated).Inf (D, live i, shut) := by
  intro hi
  obtain ⟨u, _, path, mark, _⟩ := hi.unfold
  have inv : (u.2.1 = live i ∨ u.2.1 = pending i) ∧ u.2.2 = shut := by
    clear mark
    induction path with
    | refl => exact ⟨.inl rfl, rfl⟩
    | @tail x v _ tr ih =>
      obtain ⟨d, σ, q⟩ := x
      obtain ⟨state, rfl⟩ := ih
      rcases tr with step | ⟨_, mv⟩
      · cases step with
        | @mk _ _ _ _ s _ _ _ _ hs _ =>
          have hp := hs.mem_pool
          rcases state with rfl | rfl
          · have eq : s = 0 := by simpa [live, Cfg.one] using hp
            subst s
            have r := hs.ret_inv (FMap.val_single_self _ _)
            exact ⟨.inr r.2.2, rfl⟩
          · simp [pending, live, Cfg.putOut, Cfg.dropThr, Cfg.one] at hp
      · exact (cannot_move state mv).elim
  obtain ⟨_, _, _⟩ := u
  obtain ⟨state, rfl⟩ := inv
  exact cannot_move state mark

private theorem exits (k m : ℕ) (h : k < m) : Tree.rounds count m k = Tree.ret (.inl y) := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ m => rw [Tree.rounds, count, Tree.ret_bind]; rfl
  | succ k ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ m =>
      rw [Tree.rounds, count, Tree.ret_bind]
      exact ih m (Nat.lt_of_succ_lt_succ h)

/-- In this liberal-observer example the least successful width is k+1.
No fixed width works for every input, even with the same body and observer. -/
theorem threshold (k m : ℕ) : (sys M Std.Fml.sem gated).Inf (batch m k) ↔ k < m := by
  constructor
  · intro hi
    by_contra h
    have eq : Tree.rounds count m k = Tree.ret (.inr (k - m)) := by
      simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt h)] using short m (k - m)
    unfold batch at hi
    rw [eq] at hi
    exact stalled (k - m) hi
  · intro h
    obtain ⟨n, _, hn⟩ := large k
    have hi := hn (max m n) (le_max_right _ _)
    unfold batch at hi ⊢
    rw [exits k _ (lt_of_lt_of_le h (le_max_left _ _))] at hi
    rw [exits k m h]
    exact hi

end
end SSA.Pool.StageBatch.Example
