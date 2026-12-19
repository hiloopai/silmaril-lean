module

public import Silmaril.SSA.StageSelfLock.Thms

/-! Public clients for the counterexample to Neel Krishnaswami's historical S4.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.StageSelfLock.Client
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- These are exactly the historical guards and conclusions, at identical loop bodies. -/
theorem historical :
    V76b54c82.SC.Pool.S4Hyp M sem E Heap.dom D Rs F Jr J J D body body id ∧
    ¬ V76b54c82.SC.Pool.S4MoveOk M sem E Heap.dom D Rs F Jr J J D body body id ∧
    ¬ V76b54c82.SC.Pool.S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  ⟨hypotheses, not_move, not_keep⟩

/-- The old existential progress statement and failure of universal preservation coexist. -/
theorem progress_vs_preservation :
    V76b54c82.SC.Pool.FwdRunOk M sem E Heap.dom D Rs F Jr J J D body body id ∧
    ¬ V76b54c82.SC.Pool.S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  ⟨historical_run, not_keep⟩

theorem endpoint :
    oldAt σ2 q1 σ2 x1 ∧ oldInv σ2 q1 σ2 x1 ∧
    (sys M sem R).move (real σ2 q1) false (real σ3 q2) ∧
    (sys M sem L).move (lazyS σ2 x1) false (lazyS σ2 x2) ∧
    oldAt σ3 q2 σ2 x2 ∧ ¬ oldInv σ3 q2 σ2 x2 :=
  ⟨before_release.1.1, before_release.1.2, real_move, old_match.1, old_match.2, not_after⟩

/-- Read the actual cell test even if handle and run-token names are ignored. -/
theorem rank_insufficient :
    V7f394f5c.SC.Pool.CpShR x2.pool x2.priv (Lib.part x2.env) (fun _ => 0) ∧
    V7f394f5c.SC.Pool.FwdAtW M sem E Heap.dom D Rs F τ (Tree.go body)
      1 [] gh x2 (real σ3 q2) (lazyS σ2 x2) ∧
    ¬ V7f394f5c.SC.Pool.NoExp sem σ2 (Lib.part x2.env) [] x2 ∧
    ¬ newAt σ3 q2 σ2 x2 :=
  ⟨rank_zero, revised_weak, not_cell_noExp, not_revised_strong⟩

theorem alternative :
    ∃ (θ : FinPerm ℕ) (pre : List (ℕ × ℕ)) (x : X) (l : Finset ℕ × C Z × L.Q),
      V7f394f5c.SC.Pool.S4Inv M sem E Heap.dom D Rs F Jr J body body id D
        θ pre x (real σ3 q2) l ∧ l ≠ lazyS σ2 x2 := by
  obtain ⟨θ, pre, _, x, _, l, _, _, _, hi, hn⟩ := different_match
  exact ⟨θ, pre, x, l, hi, hn⟩

end SSA.StageSelfLock.Client
