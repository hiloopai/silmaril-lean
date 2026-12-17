module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Pool.Thms

/-!
# A fixed cursor counts marks independently of internal delays

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

namespace Proofs

variable {w : List (Letter E)} {more : Tail E}

private def issued (more : Tail E) : ℕ → ℕ
  | 0 => 0
  | n + 1 => issued more n + 1 + ((more.map fun f => (f n).2).getD []).countP Letter.mark

/-- Differences count marks. A signed count permits leading letters
before the first block, without an extra register in the observer. -/
private def count (more : Tail E) (v : Cursor E) : ℤ :=
  (issued more v.block : ℤ) - (v.pending.countP Letter.mark : ℤ)

omit [DecidableEq A] [Infinite A] in
private theorem next_count {v u : Cursor E} {B N l b} (h : Read D more v B N l b u) :
    count more u = count more v + if b then 1 else 0 := by
  rcases consumes h with ⟨e, p, rfl, eq⟩ | ⟨f, rfl, p, rfl, nxt, eq⟩
  · simp only [count, p, eq, List.countP_cons]
    cases e.mark <;> simp
    omega
  · simp [count, eq, nxt, issued, p]

variable {s t : Finset A × Cfg A S W F Y × Cursor E} {n : ℕ}

private theorem move_count {b} (h : (sys M sem (along D more)).move s b t) :
    count more t.2.2 = count more s.2.2 + if b then 1 else 0 := by
  cases h with | mk _ mv _ _ _ => exact next_count mv

private theorem pre_count (r : (sys M sem (along D more)).Reach s t) :
    ∃ k : ℕ, count more t.2.2 = count more s.2.2 + k ∧ Can (sys M sem (along D more)) k s := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by omega, .zero⟩
  | @head a b e _ ih =>
    obtain ⟨k, eq, c⟩ := ih
    rcases e with st | ⟨_ | _, mv⟩
    · have same : a.2.2 = b.2.2 := by cases st; rfl
      exact ⟨k, same ▸ eq, .pre (.inl st) c⟩
    · rw [move_count mv] at eq
      exact ⟨k, by simpa using eq, .pre (.inr ⟨_, mv⟩) c⟩
    · rw [move_count mv] at eq
      simp only [↓reduceIte] at eq
      exact ⟨k + 1, by omega, .more mv c⟩

private theorem high_count (c : Can (sys M sem (along D more)) n s) :
    ∃ t, (sys M sem (along D more)).Reach s t ∧ count more s.2.2 + n ≤ count more t.2.2 := by
  induction c with
  | zero => exact ⟨_, .refl _, by omega⟩
  | more mv _ ih =>
    obtain ⟨t, r, ge⟩ := ih
    rw [move_count mv] at ge
    simp only [↓reduceIte] at ge
    exact ⟨t, (Sys.Reach.move mv).trans r, by omega⟩
  | pre e _ ih =>
    obtain ⟨t, r, ge⟩ := ih
    obtain ⟨_, eq, _⟩ := pre_count (Relation.ReflTransGen.single e)
    exact ⟨t, r.head e, by omega⟩

theorem many_of_covers (h : ∀ z,
    Covers M sem (along D more) D σ ⟨q, w, 0⟩ z → Covers M sem (along D more) D ρ ⟨q, w, 0⟩ z)
    (yes : Infs M sem (along D more) D σ ⟨q, w, 0⟩) :
    Many (sys M sem (along D more)) (D, ρ, ⟨q, w, 0⟩) := by
  obtain ⟨b, bound⟩ := bounded_of_inf yes
  have many := many_iff.mpr (fun n => ⟨b, bound n⟩)
  intro n
  obtain ⟨⟨_, _, z⟩, r, high⟩ := high_count (many n)
  obtain ⟨_, _, walk⟩ := h z ⟨_, _, r⟩
  obtain ⟨k, eq, c⟩ := pre_count walk
  dsimp only at eq high
  exact can_le c (by omega)

end Proofs
end SSA.Pool.RunLimit
