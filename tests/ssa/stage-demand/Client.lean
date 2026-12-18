module

import Silmaril.SSA.StageDemand.Heap.Thms
import all tests.ssa.«stage-batch».Delayed

/-! Use the public obstruction with the original StageBatch example
on Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageDemand.Example.Client
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg

noncomputable section
attribute [local instance] partAlg

theorem same_observer : E = StageBatch.Example.demand ∧ waiting = StageBatch.Example.wait :=
  ⟨rfl, rfl⟩

theorem separates (n : ℕ) (hn : 0 < n) : Original body n ∧ ¬ Public n :=
  ⟨original_inf n hn, public_not_inf n⟩

theorem no_first_mark {σ : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Y ⊕ ℕ)}
    {v : Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Y ⊕ ℕ) × lazyEnv.Q}
    (path : (sys M Std.Fml.sem lazyEnv).Reach
      (D, σ, .inl (LzSt.start S Y (liberal.part waiting) waiting D)) v) :
    ¬ ∃ w, (sys M Std.Fml.sem lazyEnv).move v true w :=
  waits.no_mark (by rfl) path

theorem open_gate (n : ℕ) :
    ¬ Infs M Std.Fml.sem (lazyEnv.gate fun _ => True) D
      (Cfg.one Tbl.nil 0 (Tree.rounds body n 0) emp none)
      (.inl (LzSt.start S Y (liberal.part waiting) waiting D), true) :=
  waits.not_gated_inf (by rfl) _ _

/-- The obstruction ceases to apply once the observer can mark quiet moves. -/
theorem active_can_mark :
    ¬ WaitsForResult E (fun _ => False) ({.num 1} : Set E.Q) := by
  intro h
  have tick : E.move (.num 1) ∅ ∅ .quiet true (.num 1) :=
    ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  exact Bool.noConfusion (h.other _ _ _ _ _ _ rfl tick (by intros; simp)).2

end
end SSA.Pool.StageDemand.Example.Client
