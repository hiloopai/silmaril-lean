module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs

/-!
# The budget loop and the protected resource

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

open _root_.SSA.Std (Body single_inj set_single writeAD16 step_write_iffD16)
variable {X Y : Type}

theorem bind_flip (l r : (thr ℕ).Tr X) (k : X → (thr ℕ).Tr Y) :
    Tree.bind (flip l r) k = flip (Tree.bind l k) (Tree.bind r k) := by
  erw [flip, Tree.bind_node, flip]
  refine congrArg _ (funext ?_)
  rintro (_ | _) <;> rfl

theorem count_eq (n : ℕ) :
    run (.count n) = flip (run (.count (n + 1))) (run (.trial n)) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_flip, Tree.ret_bind, Tree.ret_bind]
  rfl

theorem trial_eq (n : ℕ) : run (.trial n) = flip (run (.spend n)) (run (.count 0)) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_flip, Tree.ret_bind, Tree.ret_bind]
  rfl

theorem extra_eq : run .extra = flip (run .serve) (run (.count 0)) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_flip, Tree.ret_bind, Tree.ret_bind]
  rfl

theorem idle_eq : run (.spend 0) = flip (run (.spend 0)) (run (.spend 0)) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_flip, Tree.ret_bind]
  rfl

theorem bind_send (c : (thr ℕ).Tr X) (k : X → (thr ℕ).Tr Y) :
    Tree.bind (send c) k = send (Tree.bind c k) := by
  unfold send acquireN setOne releaseN
  erw [Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  erw [Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  erw [Tree.bind_node]

theorem spend_eq (n : ℕ) : run (.spend (n + 1)) = send (run (.spend n)) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_send, Tree.ret_bind]
  rfl

theorem serve_eq : run .serve = send (run .serve) := by
  conv_lhs => rw [run, Tree.dagger_fix, body, bind_send, Tree.ret_bind]
  rfl

theorem unequal : data (.num 0) ≠ data (.num 1) := by
  intro e
  have h := (single_inj (congrArg Prod.fst e)).2
  cases h

theorem payload (v : Val ℕ) : data v ∈ (thr ℕ).sem predicate :=
  Body.mem_sem_ptAny.mpr ⟨v, rfl⟩

theorem assemble (v : Val ℕ) : Join (share true) (data v) (holding v) :=
  ⟨join_comm (join_emp _), join_emp _⟩

theorem store_frame {g w : Heap ℕ} {v : Val ℕ} (h : Join (Heap.single 1 v) g w) :
    1 ∈ w.dom ∧ Join (Heap.single 1 (.num 1)) g (w.set 1 (.num 1)) := by
  have mem : 1 ∈ (Heap.single 1 v).dom := by simp
  have hj : Heap.IsJoin (Heap.single 1 v) g w := h
  have ha := Heap.join_set h (Finset.disjoint_left.mp hj.1 mem) (.num 1)
  rw [set_single] at ha
  exact ⟨by rw [hj.2]; exact Finset.mem_union_left _ mem, ha⟩

theorem write_step {w : Heap ℕ} (mem : 1 ∈ w.dom) :
    (model ℕ).Mt.ActStep (writeAD16 1 (.num 1)) w ∅ PUnit.unit (w.set 1 (.num 1)) := by
  obtain ⟨o, ⟨⟩, a, b, sub, _, dis, _⟩ :=
    Machine.step_op_iff.mp ((step_write_iffD16 (x := PUnit.unit) (v := .num 1)).mpr ⟨mem, rfl, rfl⟩)
  exact ⟨o, a, b, sub, dis⟩

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
