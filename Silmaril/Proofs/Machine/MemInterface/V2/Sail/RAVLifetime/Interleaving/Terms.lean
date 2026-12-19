module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Example

/-! Evaluate both sorted terms at their actual replies. The legacy tree
forgets annotations. Designated syntax is erased before evaluation. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

namespace DesignatedCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.DesignatedCode
open _root_.SSA Designated Designated.SC.Std
open Designated.Ref (CTm)
open SSA.Std (SEOpD16 numTD16 SBase)

private theorem stopped : (SSA.Tree.stop₀ : T RAVLifetime.Sig) = doneChild := by
  unfold SSA.Tree.stop₀ doneChild
  erw [SSA.Tree.thrOp₀_bind]

theorem start : DesignatedCode.program.erased.den₀ (thr Nat) PUnit.unit = alloc (fun a => alloc (body a)) := by
  dsimp only [DesignatedCode.program, CTm.erased, ETm.den₀, alloc]
  erw [val_numT]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  erw [val_numT]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  unfold DesignatedCode.body fork2 forkAt
  erw [SSA.Tree.thrOp₀_bind]
  refine congrArg (SSA.Tree.node _) ?_
  funext x
  cases x with
  | inr _ =>
    dsimp only [Sum.elim_inr, ravStore]
    simp only [SSA.Tree.bind_node, SSA.Tree.ret_bind]
    erw [val_pair, val_numT, val_var_s, val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext t
    erw [val_pair, val_numT, val_var_s, val_var_s, val_var_z, stopped]
    rfl
  | inl i =>
    dsimp only [Sum.elim_inl]
    erw [SSA.Tree.thrOp₀_bind]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    cases y with
    | inr _ =>
      dsimp only [Sum.elim_inr, ravStore]
      simp only [SSA.Tree.bind_node, SSA.Tree.ret_bind]
      erw [val_pair, val_numT, val_var_s, val_var_z, stopped]
      rfl
    | inl j =>
      dsimp only [Sum.elim_inl, joins, joinAt, ret]
      erw [SSA.Tree.thrOp₀_bind, val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [SSA.Tree.thrOp₀_bind, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [val_var_s, val_var_s, val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext x
      erw [val_var_s, val_var_s, val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [val_var_s, val_var_s, val_var_s, val_var_s, val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [val_var_s, val_var_s, val_var_z]
end DesignatedCode

namespace LegacyCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.LegacyCode
open _root_.SSA Ref Std

theorem start : SSA.Tree.forget (LegacyCode.program.den PUnit.unit) = alloc (fun a => alloc (body a)) := by
  dsimp only [LegacyCode.program, alloc]
  simp only [InfiniteScheduler.den_op, CTm.den_fork, CTm.den_join, SSA.Tree.bind_node]
  erw [val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  erw [val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  unfold LegacyCode.body fork2 forkAt
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext x
  cases x with
  | inr _ =>
    dsimp only [Sum.elim_inr, legacyStore]
    erw [SSA.Tree.forget_node, val_pair, val_numT, val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext t
    erw [SSA.Tree.forget_node, val_pair, val_numT, val_var_s, val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext t
    dsimp only [CTm.den, SSA.Tree.stopT, doneChild]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext e
    exact PEmpty.elim e
  | inl i =>
    dsimp only [Sum.elim_inl]
    erw [SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    cases y with
    | inr _ =>
      dsimp only [Sum.elim_inr, legacyStore]
      erw [SSA.Tree.forget_node, val_pair, val_numT, val_var_s, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      dsimp only [CTm.den, SSA.Tree.stopT, doneChild]
      erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
      refine congrArg (SSA.Tree.node _) ?_
      funext e
      exact PEmpty.elim e
    | inl j =>
      dsimp only [Sum.elim_inl, joins, joinAt, ret]
      erw [SSA.Tree.forget_node, val_var_s, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [SSA.Tree.forget_node, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [SSA.Tree.forget_node, val_var_s, val_var_s, val_var_s, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext x
      erw [SSA.Tree.forget_node, val_var_s, val_var_s, val_var_s, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      erw [SSA.Tree.forget_node, val_var_s, val_var_s, val_var_s, val_var_s, val_var_s, Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext t
      dsimp only [CTm.den]
      erw [SSA.Tree.forget_ret, val_var_s, val_var_s, Std.val_var_z]
end LegacyCode

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs
