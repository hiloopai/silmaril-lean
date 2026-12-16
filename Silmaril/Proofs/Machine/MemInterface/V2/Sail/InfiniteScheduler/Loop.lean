module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Rounds
import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
import Silmaril.SSA.Krishnaswami.Std.AxAgree.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

noncomputable section
theorem loop_unfold :
    loop = SSA.Tree.node ⟨.inr .acquire, (2 : Nat)⟩ fun _ =>
      SSA.Tree.node ⟨.inl (.inl .write), ((1 : Nat), Val.num 1)⟩ fun _ =>
        SSA.Tree.node ⟨.inr .release, (2 : Nat)⟩ fun _ => loop := by
  conv_lhs =>
    unfold loop worker
    rw [CTm.den, CTm.den]
    dsimp only
  erw [SSA.Tree.dagger_fix, SSA.Ref.den_lam_apply]
  erw [CTm.den_acquire, SSA.Tree.bind_node,
    SSA.Tree.bind_node, SSA.Tree.forget_node, SSA.Std.val_var_s, SSA.Std.val_var_z]
  refine congrArg (SSA.Tree.node _) ?_
  funext u
  erw [den_op, SSA.Tree.bind_node, SSA.Tree.bind_node, SSA.Tree.forget_node,
    SSA.Std.val_pair, SSA.Std.val_var_s, SSA.Std.val_var_s, SSA.Std.val_var_z, SSA.Std.val_numT]
  refine congrArg (SSA.Tree.node _) ?_
  funext v
  erw [CTm.den_release, SSA.Tree.bind_node, SSA.Tree.bind_node, SSA.Tree.forget_node,
    SSA.Std.val_var_s, SSA.Std.val_var_s, SSA.Std.val_var_z]
  refine congrArg (SSA.Tree.node _) ?_
  funext r
  erw [CTm.den, CTm.den, CTm.den, SSA.Tree.ret_bind]
  rfl

private theorem depth_node {n : Nat} {held : Bool} {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree PUnit}
    (req : dataNode a.kind → held) (cont : ∀ r, depth 2 n (after 2 held a.kind a.arg) (f r)) :
    depth 2 (n + 1) held (SSA.Tree.node a f) := by
  intro b g eq
  cases SSA.Tree.node_act_inj eq
  cases SSA.Tree.node_inj eq
  exact ⟨req, cont⟩

theorem loop_protected : Protected 2 false loop := by
  have all (n : Nat) : depth 2 n false loop ∧ depth 2 n true writing ∧ depth 2 n true releasing := by
    induction n with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ n ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [loop_unfold]; exact depth_node id (fun _ => ih.2.1)
      · unfold writing; exact depth_node id (fun _ => ih.2.2)
      · unfold releasing; exact depth_node (fun _ => rfl) (fun _ => ih.1)
  exact fun n => (all n).1

theorem loop_supported : HasSupp loop := by
  exact ⟨_, SSA.Tree.forget_supports (worker.supports_den ((PUnit.unit, (1 : Nat)), (2 : Nat)))⟩

theorem worker_trees (i : Thr Nat) (ok : i = Thr.main ∨ i = .inl 3) :
    workers.pool.tree i = some loop := by
  rcases ok with rfl | rfl
  · change ((St.init loop).addThr 3 loop).tree Thr.main = _
    rw [St.tree_addThr_of_ne (show Thr.main ≠ Sum.inl (3 : Nat) from fun bad => nomatch bad)]
    exact St.tree_init_main loop_supported
  · exact St.tree_addThr_self _ _ loop_supported

theorem workers_protected : Invariant 0 2 start := by
  have dom : workers.pool.thr.dom = {3} := by
    simp [workers, St.thr_setLock, St.thr_dom_addThr, St.thr_init, FMap.empty]
  refine ⟨by simp [start, site, workers], by simp [start, site, dom], ?_⟩
  intro i t here
  have ok : i = Thr.main ∨ i = .inl 3 := by
    cases i with
    | inr => exact .inl rfl
    | inl j =>
      have mem := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨t, here⟩)
      simp [start, site, dom] at mem
      exact .inr (congrArg Sum.inl mem)
  have eq := Option.some.inj (here.symm.trans (worker_trees i ok))
  exact ⟨false, eq.symm ▸ loop_protected, by simp⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
