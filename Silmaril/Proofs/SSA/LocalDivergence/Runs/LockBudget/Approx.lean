module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Flip

/-!
# Exact cutoffs at the choice between perpetual and budgeted service

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

private def recode (m : ℕ) : Stage → Stage
  | .extra => match m with | 0 => .count 0 | n + 1 => .trial n
  | .serve => .spend m
  | s => s

private theorem cut_eq (m : ℕ) (x : Stage) : Tree.cutOff body fallback m x = run (recode m x) := by
  induction m generalizing x with
  | zero =>
    rw [Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
    cases x <;> rfl
  | succ m ih =>
    rw [Tree.cutOff_succ]
    rcases x with n | n | (_ | n) | _ | _
    all_goals rw [body]; first | erw [bind_flip] | erw [bind_send]
    all_goals simp only [Tree.ret_bind, Sum.elim_inr, ih, recode]
    · exact (count_eq n).symm
    · exact (trial_eq n).symm
    · exact idle_eq.symm
    · exact (spend_eq n).symm
    · exact (trial_eq m).symm
    · exact (spend_eq m).symm

variable {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} {D : Finset ℕ} {q z : E.Q}
  {t : ℕ} {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml} {o : Option (thr ℕ).Fml}

/-- Either fall-back can silently keep flipping even with arbitrary peers. -/
theorem idle (x : Stage) (diff : fallback x ≠ run x) (U : Finset ℕ) (σ : Config) (q : E.Q) (t : ℕ) (p : Owned)
    (ht : σ.pool.val t = some (fallback x, p)) (fit : Fits (thr ℕ).sem σ (E.part q)) :
    (sys (model ℕ).Mt (thr ℕ).sem E).Div (U, σ, q) := by
  let ready := fun s : Stage => (∃ n, s = .count n) ∨ s = .spend 0
  have loop : ∀ s, ready s → ∃ v u, run s = flip (run v) (run u) ∧ ready v := by
    rintro _ (⟨n, rfl⟩ | rfl)
    · exact ⟨_, _, count_eq n, .inl ⟨_, rfl⟩⟩
    · exact ⟨_, _, idle_eq, .inr rfl⟩
  have first : ∃ s, fallback x = run s ∧ ready s := by
    cases x with
    | extra => exact ⟨_, rfl, .inl ⟨0, rfl⟩⟩
    | serve => exact ⟨_, rfl, .inr rfl⟩
    | _ => exact (diff rfl).elim
  obtain ⟨s, e, ok⟩ := first
  rw [e] at ht
  let P := fun v : Finset ℕ × Config × E.Q =>
    Fits (thr ℕ).sem v.2.1 (E.part v.2.2) ∧ ∃ s, ready s ∧ v.2.1.pool.val t = some (run s, p)
  refine ⟨P, ⟨fit, s, ok, ht⟩, ?_⟩
  rintro ⟨A, ρ, z⟩ ⟨⟨w, f⟩, u, good, h⟩
  obtain ⟨v, a, eq, next⟩ := loop _ good
  rw [eq] at h
  have b := turn (D := A) f h true
  refine .inr ⟨_, b, ?_, v, next, FMap.val_insert_self _ _ _⟩
  exact ⟨w, (fitsAt_setThr_tree h).mpr f⟩

variable [MulAction (FinPerm ℕ) E.Q] (sub : names ⊆ D) (start : Start E D T t (share false) o q)
  (fit : Fits (thr ℕ).sem (Cfg.one T t (run (.count 0)) (share false) o) (E.part q))

include sub start fit in
theorem prelude (m : ℕ) :
    (sys (model ℕ).Mt (thr ℕ).sem E).SReach (D, Cfg.one T t (run (.count 0)) (share false) o, q)
      (D, Cfg.one T t (Tree.cutOff body fallback m .extra) (share false) o, q) := by
  rw [cut_eq]
  have walk : ∀ k, (sys (model ℕ).Mt (thr ℕ).sem E).SReach
      (D, Cfg.one T t (run (.count 0)) (share false) o, q)
      (D, Cfg.one T t (run (.count k)) (share false) o, q) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (advance sub start fit (count_eq k) true)
  cases m with
  | zero => exact .refl
  | succ k => exact (walk k).tail (advance sub start fit (count_eq k) false)

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
