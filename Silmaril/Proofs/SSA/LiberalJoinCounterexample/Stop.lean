module

public import Silmaril.SSA.LiberalJoinCounterexample.Defs
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Resources
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Relation

/-! Independent Silmaril proof of Neel Krishnaswami's mismatch between the
auxiliary table in `MvOk` and the actual table of the merged pool. -/

public section

namespace SSA.LiberalJoinCounterexample.Proofs

open Pool Nom SepAlg
open V2e3b0cdc.SC.Pool (LibJoin LibJoinOk)
open scoped Pointwise ProdAlg

attribute [local instance] resourceAlg

theorem auxiliary_stop : MvOk sem (held 0 1) (stop 0 1) emp := by
  let T : Tbl ℕ (Heap ℕ) (Std.Fml ℕ) := ⟨FMap.empty, FMap.single 1 (orphan 0, .running)⟩
  have entry : T.th.val 1 = some (orphan 0, .running) := FMap.val_single_self _ _
  exact ⟨T, _, EAct.stop 1 (orphan 0) (handle 0) (held_join 0 1) entry
    (.stop 1 (orphan 0) (handle 0) entry payload (join_emp _))⟩

theorem source_move (mark : Bool) : (sys M sem (liberal mark)).move source mark successor := by
  have per : (liberal mark).move before ∅ ∅ (stop 0 1) mark after := by
    refine .inr ⟨.env ⟨0, 1, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
      auxiliary_stop (product (join_comm (join_emp _))), rfl, rfl⟩
    intro l h
    cases h
    exact Finset.disjoint_empty_left _
  have mv : Move sem outside ((liberal mark).part before) (stop 0 1) outside
      ((liberal mark).part after) := by
    rw [(visible mark).1, (visible mark).2]
    exact .node (EAct.gone 1 (orphan 0) (handle 0) (join_comm (join_emp _)) rfl payload)
      (Finset.disjoint_empty_left _)
  have h : (sys M sem (liberal mark)).move source mark
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), outside, after) :=
    EMove.mk (fit_before mark) per mv ⟨_, fit_after mark⟩ (Finset.disjoint_empty_left _)
  rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

-- The merged table has no entry at 1. Consuming a run token alone
-- cannot also remove the handle at 0, regardless of the formula.
theorem no_merged_stop {T : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)} :
    ¬ EAct sem merged.toTbl (held 0 1) (.stop 1 (handle 0)) T emp := by
  intro act
  cases act with
  | stop _ _ _ _ entry _ => rw [orphaned.2.2.1] at entry; cases entry
  | gone _ Q _ hj _ _ =>
    have e := join_func hj (join_comm (join_emp (runTok (Heap ℕ) 1 Q)))
    have k := congrArg (fun p : Resource => p.2.1.val 0) e
    simp [held, handle, hdl, runTok] at k
  | node plain _ => exact plain

theorem no_target_move (mark b : Bool) (w : Finset ℕ × Config × State) :
    ¬ (sys M sem (observer mark)).move target b w := by
  intro h
  rcases h with ⟨_, per, mv, _⟩
  obtain ⟨c, t, _, e, _, _, rfl, _, rfl⟩ := per
  cases e
  cases mv with
  | node act _ => exact no_merged_stop act

theorem no_matching_step (mark : Bool) {π : FinPerm ℕ} {w : Finset ℕ × Config × State}
    {m : Config} (st : (sys M sem (observer mark)).step target w) :
    ¬ LibJoin M sem (observer mark) ∅ π successor w m := by
  intro rel
  have e := rel.env
  rcases st with ⟨_, _, _⟩
  change some (0, 1) = none at e
  cases e

theorem not_libJoinOk (mark : Bool) : ¬ LibJoinOk M sem (observer mark) ∅ := by
  intro ok
  obtain ⟨π, w, m, matchMove, rel⟩ :=
    (ok 1 source successor target merged (related mark)).2.1 mark (source_move mark)
  rcases matchMove with ⟨_, st⟩ | mv
  · exact no_matching_step mark st rel
  · exact no_target_move mark mark w mv

end SSA.LiberalJoinCounterexample.Proofs
