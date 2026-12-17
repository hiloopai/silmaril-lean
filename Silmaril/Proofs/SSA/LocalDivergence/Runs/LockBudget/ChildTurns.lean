module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Word
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Flip
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts

/-!
# An unjoined sender and turn-by-turn executions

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

open Child Sys.MarkBudget

variable {D V : Finset ℕ} {σ ρ : Config} {s x y : Stage} {i : ℕ}

theorem turn_system (h : Turn D σ i V ρ) : system.step (D, σ, .wait) (V, ρ, .wait) := by
  obtain ⟨_, _, fit, st, rfl⟩ := h
  exact .mk fit st (by simp)

theorem know_pair (r : system.SReach (names, entry s, .wait) (D, (pair s).ready s, .wait)) (u : Stage) :
    Known observer D ((pair s).ready u) .wait := by
  have k := Known.reach Heap.w1 r.reach (start.known (valid_entry s).sup)
  obtain ⟨mem, _, part⟩ := Cfg.supports_thr k.pool (pair_live s s).1
  have support := (validity u).sup.mono (Finset.coe_subset.mpr (reach_names r.reach))
  have update := Cfg.supports_setThr k.pool mem support (supports_iff_supp.mpr part)
  change Supports (↑D : Set ℕ) (((pair s).ready s).setThr 3 (run u) (share false)) at update
  rw [pair_update] at update
  exact ⟨k.env, update, k.state⟩

theorem idle_turn (known : Known observer D σ .wait) (fit : Fits (thr ℕ).sem σ (share false))
    {p : Owned} (ht : σ.pool.val i = some (run (.spend 0), p)) : Turn D σ i D σ := by
  obtain ⟨z, f⟩ := fit
  have head := ht
  rw [idle_eq] at head
  have st := flip_step f head true
  simp only [↓reduceIte, Cfg.setThr_self ht] at st
  exact ⟨z, _, f, st, by rw [Finset.union_eq_left.mpr (known.supp_whole f), Finset.union_eq_left.mpr (known.supp_whole f)]⟩

theorem child_turn (known : Known observer D ((pair s).ready x) .wait) (fit : (pair s).Fitting)
    {a b : Stage} (eq : run x = flip (run a) (run b)) (opt : Bool) :
    Turn D ((pair s).ready x) 3 D ((pair s).ready (if opt then a else b)) := by
  obtain ⟨z, f⟩ := Sender.ready_fits fit x
  have ht := (pair_live s x).1
  rw [eq] at ht
  have step := flip_step f ht opt
  have put : ((pair s).ready x).setThr 3 (if opt then run a else run b) (share false) =
      (pair s).ready (if opt then a else b) := by
    cases opt <;> exact pair_update ..
  rw [put] at step
  exact ⟨z, _, f, step, by rw [Finset.union_eq_left.mpr (known.supp_whole f), Finset.union_eq_left.mpr (known.supp_whole f)]⟩

theorem child_many : Many scheduled (names, entry (.count 0), ⟨.wait, [], 0⟩) := by
  obtain ⟨K, r, fit⟩ := launch_reach (.count 0)
  exact fun n => prepend (lift_walk r 0).reach (Sender.many fit K 0 n)

theorem child_completed (n : ℕ) :
    ∃ V σ, scheduled.Reach (names, entry (.count 0), ⟨.wait, [], 0⟩) (V, σ, ⟨.wait, [], n⟩) ∧
      Live σ (.spend 0) ∧ Turn V σ 2 V σ ∧ Turn V σ 3 V σ ∧ ∀ b t, ¬ system.move (V, σ, .wait) b t := by
  obtain ⟨K, r, fit⟩ := launch_reach (.count 0)
  obtain ⟨V, path⟩ := Sender.finish fit K n
  have both := pair_live (.count 0) (.spend 0)
  have known := (know_pair r (.spend 0)).mono (reach_names path)
  have good := Sender.ready_fits fit (.spend 0)
  exact ⟨V, _, (lift_walk r 0).reach.trans path, both, idle_turn known good both.2.1,
    idle_turn known good both.1, fun _ _ => uncharged rfl⟩

/-- Insert a parent turn between every pair of consecutive marks. -/
theorem service_cycle :
    ∃ K σ, scheduled.SReach (names, entry .extra, ⟨.wait, [], 0⟩) (K, σ, ⟨.wait, [], 0⟩) ∧
      Live σ .serve ∧ ∀ V ⊇ K, ∀ i, Turn V σ 2 V σ ∧
        ∃ W a b, V ⊆ W ∧ scheduled.SReach (V, σ, ⟨.wait, [], i⟩) a ∧ scheduled.move a true b ∧
          scheduled.Reach b (W, σ, ⟨.wait, [], i + 1⟩) := by
  obtain ⟨K, r, fit⟩ := launch_reach .extra
  have commit := turn_system (child_turn (know_pair r _) fit extra_eq true)
  have both := pair_live .extra .serve
  refine ⟨K, _, lift_walk (r.tail commit) 0, both, fun V inc i => ?_⟩
  have idle := idle_turn ((know_pair r _).mono inc) (Sender.ready_fits fit _) both.2.1
  obtain ⟨W, _, _, path, mark, back⟩ := Sender.block fit serve_eq V i
  have sub := reach_names (path.reach.trans ((Sys.Reach.move mark).trans back))
  exact ⟨idle, W, _, _, sub, path, mark, back⟩

theorem child_unlimited : scheduled.Inf (names, entry .extra, ⟨.wait, [], 0⟩) := by
  obtain ⟨K, σ, r, _, wins⟩ := service_cycle
  let P := fun t => ∃ V ⊇ K, ∃ i, scheduled.Reach t (V, σ, ⟨.wait, [], i⟩)
  refine ⟨P, ⟨K, subset_rfl, 0, r.reach⟩, ?_⟩
  rintro t ⟨V, sub, i, walk⟩
  obtain ⟨idle, W, a, b, inc, path, mark, back⟩ := wins V sub i
  have p := lift_walk (Relation.ReflTransGen.single (turn_system idle)) i
  exact ⟨a, b, (walk.trans p.reach).trans path.reach, mark, W, sub.trans inc, i + 1, back⟩

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
