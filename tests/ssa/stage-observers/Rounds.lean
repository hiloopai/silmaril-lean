module

import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import Silmaril.SSA.RunCong.Choice.Scheduler.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-! The public LockBudget API gives validity of the whole program.
Here we check validity at the individual feedback boundaries on
Neel Krishnaswami's standard heap, using the same half-share invariant. -/

namespace SSA.Pool.StageObservers.Lock

open Nom SepAlg SSA.Designated.SC.Std LockBudget
open SSA.Designated.Ref (Model)
open scoped ProdAlg Pointwise

noncomputable section
attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

abbrev HalfShare (X : Type) : Set (X × SplitJoin.Owned) := {z | z.2 = share false}
abbrev ValidRound (u : (thr ℕ).Tr (Unit ⊕ LockBudget.Stage)) (p : SplitJoin.Owned) :=
  ValidRuns (model ℕ).Mt (thr ℕ).sem (fun _ => sumPost Set.univ (HalfShare LockBudget.Stage)) (fun _ => ∅) names u p

private abbrev next (s : LockBudget.Stage) : (thr ℕ).Tr (Unit ⊕ LockBudget.Stage) := Tree.ret (.inr s)

private theorem feedback (s : LockBudget.Stage) : ValidRound (next s) (share false) :=
  ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => rfl)

private theorem choice (s t : LockBudget.Stage) : ValidRound (flip (next s) (next t)) (share false) := by
  have h := (model ℕ).flipS.validRuns_choice (feedback s) (feedback t)
  have pick : (model ℕ).flipS.pick (next s) (next t) = Sum.elim (fun _ => next s) (fun _ => next t) := by
    funext u
    rcases u with ⟨⟩ | ⟨⟩
    · exact (model ℕ).flipS.pick_l _ _
    · exact (model ℕ).flipS.pick_r _ _
  rw [(model ℕ).flipS.thrF_op_bind, pick] at h
  exact h

private theorem write {g w : Heap ℕ} {v : Val ℕ} (j : Join (Heap.single 1 v) g w) :
    (model ℕ).Mt.step (SSA.Std.writeAD16 1 (.num 1)) w ≠ none ∧
    Join (Heap.single 1 (.num 1)) g (w.set 1 (.num 1)) := by
  have mem : 1 ∈ (Heap.single 1 v).dom := by simp
  have hj : Heap.IsJoin (Heap.single 1 v) g w := j
  have has : 1 ∈ w.dom := by rw [hj.2]; exact Finset.mem_union_left _ mem
  obtain ⟨_, _, defined, _⟩ := Machine.step_op_iff.mp
    ((SSA.Std.step_write_iffD16 (x := PUnit.unit) (v := .num 1)).mpr ⟨has, rfl, rfl⟩)
  refine ⟨Option.ne_none_iff_exists'.mpr ⟨_, defined⟩, ?_⟩
  simpa only [SSA.Std.set_single] using Heap.join_set j (Finset.disjoint_left.mp hj.1 mem) (.num 1)

-- The acquire/write/release proof follows the validity proof for LockBudget.
-- Only the sender's unlocked half-share goes to the next round.
private theorem transmit (s : LockBudget.Stage) : ValidRound (send (next s)) (share false) := by
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) SSA.Std.localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) SSA.Std.equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) SSA.Std.noInventD16 w
  have combine (v : Val ℕ) : Join (share true) (data v) (holding v) :=
    ⟨join_comm (join_emp _), join_emp _⟩
  have rel : ValidRound (releaseN 0 (next s)) (holding (.num 1)) := by
    refine ValidRuns.release w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) ?_ (cl := halfCell true predicate) rfl (SSA.Std.precise predicate)
      (join_comm (combine _)) (SSA.Std.Body.mem_sem_ptAny.mpr ⟨_, rfl⟩) (join_emp _) ?_
    · intro π fix
      erw [Tree.smul_node_mk, show π • (0 : ℕ) = 0 from fix 0 (by simp [names])]
      exact congrArg _ (funext fun _ => (feedback s).sup π fix)
    · intro p j
      have same : p = share false := join_func j (join_comm (join_emp _))
      exact same.symm ▸ feedback s
  have store (v : Val ℕ) : ValidRound (setOne (releaseN 0 (next s))) (holding v) := by
    refine ValidRuns.base w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) ?_ ?_
    · intro π fix
      erw [Tree.smul_node_mk, show π • ((1, Val.num 1) : ℕ × Val ℕ) = (1, .num 1) from
        Prod.ext (fix 1 (by simp [names])) rfl]
      exact congrArg _ (funext fun _ => rel.sup π fix)
    intro g z j
    obtain ⟨defined, frame⟩ := write j
    refine ⟨defined, ?_⟩
    rintro B b _ ⟨o, step, out, sub, dis⟩ fresh
    have apart : Disjoint B (supp (SSA.Std.writeAD16 (1 : ℕ) (.num 1))) := by
      apply fresh.mono_right
      rw [SSA.Std.supp_writeAD16]
      exact Finset.union_subset (by simp [names]) (supp_subset fun _ _ => rfl)
    obtain ⟨_, _, rfl⟩ := SSA.Std.step_write_iffD16.mp (Machine.step_op_iff.mpr
      ⟨o, b, step, out, sub, apart, dis, rfl⟩)
    exact ⟨_, frame, rel.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ValidRuns.acquire w pers eqv ni (thr ℕ).sem_smul (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl) ?_ (cl := halfCell false predicate) rfl (join_comm (join_emp _)) ?_
  · intro π fix
    erw [Tree.smul_node_mk, show π • (0 : ℕ) = 0 from fix 0 (by simp [names])]
    exact congrArg _ (funext fun _ => (store (.num 0)).sup π fix)
  intro p mem x y h j
  obtain ⟨v, rfl⟩ := SSA.Std.Body.mem_sem_ptAny.mp mem
  have held : x = share true := join_func h (join_comm (join_emp _))
  rw [held] at j
  rw [join_func j (combine v)]
  exact (store v).mono Finset.subset_union_left

theorem validRound (s : LockBudget.Stage) : ValidRound (LockBudget.body s) (share false) := by
  rcases s with n | n | (_ | n) | _ | _ <;> first | exact choice _ _ | exact transmit _

end
end SSA.Pool.StageObservers.Lock
