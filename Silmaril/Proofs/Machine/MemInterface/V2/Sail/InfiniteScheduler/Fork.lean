module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Code
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Programs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

noncomputable section
theorem den_op {Γ : Ctx SSA.Std.sig} {l : SSA.Std.sig.LTy}
    (f : SSA.Std.sig.EOp) (v : Tm SSA.Std.sig .pure Γ (SSA.Std.sig.esrc f))
    (r : CTm (SSA.Std.thr Nat) (SSA.Std.sig.etrg f :: Γ) l .reg) (γ : (SSA.Std.model Nat).env Γ) :
    (CTm.op f v r).den γ =
      SSA.Tree.node (⟨.inl (.inl f), (SSA.Std.model Nat).val v γ⟩ :
        (thrSigF Nat (SSA.Std.thr Nat).Fml (SSA.Std.model Nat).sig).Act) fun b => r.den (γ, b) := by
  rw [CTm.den]
  unfold Model.act actT SSA.Tree.op
  erw [SSA.Tree.thrF_node, SSA.Tree.bind_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  erw [SSA.Tree.thrF_ret, SSA.Tree.ret_bind]

theorem fork_protected (a k : Nat) : Protected k false (forkTree a k) := by
  simp only [forkTree, forkBody, SSA.Std.child2, SSA.Std.rest2, den_op,
    CTm.den_fork, CTm.den_join, CTm.den_acquire, CTm.den_release,
    CTm.den_destroy, SSA.Tree.bind_node]
  erw [SSA.Tree.forget_node]
  refine protected_node.mpr ⟨id, ?_⟩
  intro b
  cases b <;> simp only [Sum.elim_inl, Sum.elim_inr]
  all_goals
    erw [SSA.Tree.forget_node]
    repeat' erw [SSA.Std.val_var_s]
    erw [SSA.Std.val_var_z]
    refine protected_node.mpr ⟨id, ?_⟩
    intro u
    erw [SSA.Tree.forget_node]
    refine protected_node.mpr ⟨?_, ?_⟩
    · intro _; change (k == k) = true; simp
    intro r
    repeat'
      erw [SSA.Tree.forget_node]
      refine protected_node.mpr ⟨fun no => Bool.noConfusion no, ?_⟩
      intro x
  · simp only [CTm.den, Model.val, Model.var]
    erw [SSA.Tree.forget_ret]
    exact protected_ret _
  · simp only [CTm.den, SSA.Tree.stopT]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    exact protected_node.mpr ⟨id, fun y => PEmpty.elim y⟩

theorem prog2_erased :
    MixedScheduler.lockStart.pool.tree Thr.main =
      some (SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ entryTree) := by
  have hs := SSA.Tree.forget_supports ((SSA.Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)
  refine (St.tree_init_main ⟨_, hs⟩).trans (congrArg some ?_)
  simp only [prog2_body, den_op, CTm.den_newlock]
  erw [SSA.Std.val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  erw [SSA.Tree.forget_node]
  rfl

end
end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
