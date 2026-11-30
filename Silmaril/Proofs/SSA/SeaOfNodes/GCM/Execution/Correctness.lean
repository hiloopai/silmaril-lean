module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Defs

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution.Proofs

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block Cfg Frame Terminator)
open Silmaril.MLIR.Pure (Code Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}

private theorem block_eval_branch_target {Γ : List Width} (code : Block Op Label Γ Result)
    (env : Env Γ) {next : Frame Label}
    (taken : code.eval evalOp (fun term vals => term.eval vals) env = .inl next) :
    ∃ slot, (shape.ofBlock code).target slot = some ⟨next.argsTy, next.label⟩ := by
  induction code with
  | terminator term =>
    cases term with
    | br edge =>
      have identity := Sum.inl.inj taken
      subst next
      exact ⟨.jump, rfl⟩
    | condBr test ifTrue ifFalse =>
      simp only [Code.eval, Terminator.eval] at taken
      split at taken
      · have identity := Sum.inl.inj taken
        subst next
        exact ⟨.onTrue, rfl⟩
      · have identity := Sum.inl.inj taken
        subst next
        exact ⟨.onFalse, rfl⟩
    | ret values => cases taken
  | letOp op operands rest ih =>
    exact ih (.cons (evalOp op (operands.eval env)) env) taken

theorem evalAt_branch_target {current : Option (Frame Label)} {next : Frame Label}
    (taken : evalAt cfg evalOp input current = .inl next) :
    ∃ slot, (shape cfg (blockId current)).target slot = some ⟨next.argsTy, next.label⟩ := by
  cases current with
  | none => exact block_eval_branch_target cfg.entry input taken
  | some frame => exact block_eval_branch_target (cfg.block frame.label) (frame.args.append input) taken

private theorem runPrefixFrom_result (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (input : Env Input) (fuel : Nat) (current : Option (Frame Label)) :
    (runPrefixFrom cfg evalOp input fuel current).result =
      match current with
      | none => cfg.run evalOp fuel input
      | some frame => cfg.runFrom evalOp fuel input frame := by
  induction fuel generalizing current with
  | zero => cases current <;> rfl
  | succ fuel ih =>
    cases current <;> simp only [runPrefixFrom, evalAt, Cfg.run, Cfg.runFrom, Cfg.runBlock]
    all_goals
      split
      · rename_i next taken
        rw [taken]
        exact ih (some next)
      · rename_i result returned
        rw [returned]

theorem runPrefix_result (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (fuel : Nat) (input : Env Input) :
    (runPrefix cfg evalOp fuel input).result = cfg.run evalOp fuel input :=
  runPrefixFrom_result cfg evalOp input fuel none

private theorem reachable_of_mem_runPrefixFrom {fuel : Nat} {current : Option (Frame Label)}
    {b : BlockId Label} (start : Reachable cfg (blockId current))
    (visited : b ∈ (runPrefixFrom cfg evalOp input fuel current).visited) : Reachable cfg b := by
  induction fuel generalizing current with
  | zero => exact (List.not_mem_nil visited).elim
  | succ fuel ih =>
    rw [runPrefixFrom] at visited
    split at visited
    · rename_i next taken
      rcases List.mem_cons.mp visited with rfl | later
      · exact start
      · obtain ⟨slot, edge⟩ := evalAt_branch_target taken
        obtain ⟨past, path⟩ := start
        exact ih (current := some next) ⟨_, path.step slot edge⟩ later
    · rw [List.mem_singleton.mp visited]
      exact start

theorem reachable_of_mem_runPrefix {fuel : Nat} {b : BlockId Label}
    (visited : b ∈ (runPrefix cfg evalOp fuel input).visited) : Reachable cfg b :=
  reachable_of_mem_runPrefixFrom (current := none) ⟨[none], .entry⟩ visited

end Silmaril.SSA.SeaOfNodes.GCM.Execution.Proofs
