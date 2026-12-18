module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms
import all tests.ssa.«stage-observers».Lock

/-! The unwrapped sender needs more than every finite bottom cutoff.
Uses the public LockBudget example of Neel Krishnaswami's SC heap. -/

namespace SSA.Pool.StageObservers.Lock

open Nom SepAlg SSA.Designated.SC.Std LockBudget
open scoped ProdAlg Pointwise
noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

-- Two marks force a pool step. Choose its first occurrence, before
-- which only the table and observer may have changed.
private theorem firstStep {s : V} (inf : system.Inf s) :
    ∃ v w : V, v.2.1.pool = s.2.1.pool ∧ system.step v w ∧ system.Inf w := by
  by_contra no
  have walk {u v : V} (p : system.Reach u v) (eq : u.2.1.pool = s.2.1.pool) (hi : system.Inf v) :
      v.2.1.pool = s.2.1.pool ∧ (Spent u → Spent v) := by
    induction p with
    | refl => exact ⟨eq, id⟩
    | tail _ edge ih =>
      obtain ⟨same, _⟩ := ih (.of_reach (.single edge) hi)
      rcases edge with step | ⟨_, move⟩
      · exact (no ⟨_, _, same, step, hi⟩).elim
      · refine ⟨?_, fun _ => (move_spent move).1⟩
        cases move with
        | mk _ _ act _ _ => exact act.pool_eq.trans same
  obtain ⟨_, v, p, m, tail⟩ := inf.unfold
  obtain ⟨_, _, r, n, next⟩ := tail.unfold
  have same := (walk (p.trans (.move m)) rfl tail).1
  have used := (walk r same (.of_move n next)).2 (move_spent m).1
  cases (move_spent n).2 used

private abbrev Code := (thr ℕ).Tr Unit
private def EndsMarks (c : Code) : Prop :=
  ∀ (s : V) p, s.2.1.pool.dom ⊆ {2} → s.2.1.pool.val 2 = some (c, p) → ¬ system.Inf s

private theorem bottom : EndsMarks ⊥ := by
  intro s p one head hi
  obtain ⟨_, _, same, step, _⟩ := firstStep hi
  cases step with
  | @mk _ _ _ _ i _ _ _ _ st _ =>
    have eq : i = 2 := Finset.mem_singleton.mp (one (same ▸ st.mem_pool))
    subst i
    exact st.not_bot (same.symm ▸ head)

private theorem node {a : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act} {κ}
    (nf : a.kind ≠ .inr .fork) (ns : a.kind ≠ .inr .stop) (all : ∀ x, EndsMarks (κ x)) :
    EndsMarks (Tree.node a κ) := by
  intro s p one head hi
  obtain ⟨_, _, same, step, tail⟩ := firstStep hi
  cases step with
  | @mk _ σ ρ _ i _ _ _ _ st _ =>
    have eq : i = 2 := Finset.mem_singleton.mp (one (same ▸ st.mem_pool))
    subst i
    have hit : σ.pool.val 2 = some (Tree.node a κ, p) := same.symm ▸ head
    have alone : ρ.pool.dom ⊆ {2} := by
      refine (st.pool_dom_of_not_fork ?_).trans (same.symm ▸ one)
      intro P Q f q he
      exact nf (congrArg ActSig.Act.kind (Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (hit.symm.trans he)))))
    rw [← Tree.bind_ret (Tree.node a κ)] at hit
    obtain ⟨b, f, x, q, root, child, _⟩ := st.cont (k' := Tree.ret) hit
      (fun y => (Tree.ret_ne_node y a κ).symm)
      (fun _ e => ns (congrArg ActSig.Act.kind (Tree.node_act_inj e)))
      (fun _ _ _ _ => rfl)
    obtain rfl := Tree.node_act_inj root
    obtain rfl := Tree.node_inj root
    rw [Tree.bind_ret] at child
    exact all x _ q alone child tail

private theorem finite (n : ℕ) (s : LockBudget.Stage) : EndsMarks (Tree.cutOff LockBudget.body (fun _ => ⊥) n s) := by
  induction n generalizing s with
  | zero =>
    have eq : Tree.cutOff LockBudget.body (fun _ => ⊥) 0 s = ⊥ :=
      Tree.ret_bind (Sum.inr s) (Sum.elim Tree.ret (fun _ => ⊥))
    rw [eq]
    exact bottom
  | succ n ih =>
    rw [Tree.cutOff_succ]
    let next := Tree.cutOff LockBudget.body (fun _ => ⊥) n
    have choice (x y : LockBudget.Stage) : EndsMarks
        (Tree.bind (flip (Tree.ret (.inr x)) (Tree.ret (.inr y))) (Sum.elim Tree.ret next)) := by
      erw [LockBudget.flip, Tree.bind_node]
      refine node (fun h => nomatch h) (fun h => nomatch h) ?_
      rintro (_ | _) <;> erw [Tree.ret_bind] <;> exact ih _
    have post (x : LockBudget.Stage) : EndsMarks (Tree.bind (send (Tree.ret (.inr x))) (Sum.elim Tree.ret next)) := by
      unfold send acquireN setOne releaseN
      erw [Tree.bind_node]
      refine node (fun h => nomatch h) (fun h => nomatch h) (fun _ => ?_)
      erw [Tree.bind_node]
      refine node (fun h => nomatch h) (fun h => nomatch h) (fun _ => ?_)
      erw [Tree.bind_node]
      refine node (fun h => nomatch h) (fun h => nomatch h) (fun _ => ?_)
      rw [Tree.ret_bind]
      exact ih x
    cases s with
    | count _ | trial _ | extra => exact choice _ _
    | serve => exact post _
    | spend m =>
      cases m with
      | zero => exact choice _ _
      | succ _ => exact post _

/-- At the original round boundaries, no finite bottom cutoff of
the lock program supports the infinite sequence of marks. -/
theorem noCutoff (D : Finset ℕ) : ¬ MarksAtCutoff (model ℕ).Mt (thr ℕ).sem observer D table 2
    LockBudget.body .extra (share false) none .wait := by
  rintro ⟨n, inf⟩
  exact finite n .extra _ _ subset_rfl (FMap.val_single_self ..) inf

end
end SSA.Pool.StageObservers.Lock
