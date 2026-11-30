module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi.ExecutionProofs

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Edge Frame)

variable {Γ Δ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

private theorem evalColumn_eq (env : Env Γ) (column : PhiView.Arguments (Types Γ) (Types Δ)) :
    evalColumn env column = (operands column).eval env := by
  induction Δ with
  | nil => rfl
  | cons width rest ih => exact congrArg (Env.cons _) (ih fun i => column i.succ)

private theorem frame_eq (rows : Rows g) (arrival : Incoming) (env : Env (arrival.select Γ (carried ++ Γ))) :
    rows.frame arrival env = ⟨.header, rows.readColumn arrival (terminalEnv (predecessor g arrival) env)⟩ := by
  exact congrArg (fun args : Env carried => (⟨.header, args⟩ : Frame (Label carried result)))
    (evalColumn_eq (Δ := carried) (terminalEnv (predecessor g arrival) env)
      (rows.view.table.column (rows.occurrence arrival))).symm

theorem entry_eval (rows : Rows g) (input : Env Γ) :
    (lower g).entry.eval evalOp (fun term env => term.eval env) input = .inl (rows.enter input) :=
  (rows.entry_eval input).trans (congrArg Sum.inl (frame_eq rows .entry input))

set_option backward.isDefEq.respectTransparency false in
theorem header_eval (rows : Rows g) (input : Env Γ) (old : Env carried) :
    ∃ next, rows.headerStep? input old = some next ∧
      ((lower g).block .header).eval evalOp (fun term env => term.eval env) (old.append input) = .inl next := by
  let env := terminalEnv (predecessor g .backedge) (old.append input)
  obtain ⟨test, exit, term⟩ := rows.latch_terminator
  let next := if (env.get test).getLsbD 0 then
    (⟨.header, rows.readColumn .backedge env⟩ : Frame (Label carried result))
    else (⟨.exit, exit⟩ : Edge (Label carried result) _).eval env
  refine ⟨next, ?_, ?_⟩
  · unfold Rows.headerStep?
    dsimp only
    rw [term]
  · change (predecessor g .backedge).eval evalOp (fun term env => term.eval env) (old.append input) = _
    rw [eval_terminal, term]
    change Sum.inl (if _ then (rows.edge .backedge).eval env
      else (⟨.exit, exit⟩ : Edge (Label carried result) _).eval env) = _
    rw [show (rows.edge .backedge).eval env = ⟨.header, rows.readColumn .backedge env⟩ from
      frame_eq rows .backedge (old.append input)]

set_option backward.isDefEq.respectTransparency false in
theorem runFrom_eq (rows : Rows g) (input : Env Γ) (fuel : Nat) (frame : Frame (Label carried result)) :
    rows.runFrom input fuel frame = (lower g).runFrom evalOp fuel input frame := by
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    rcases frame with ⟨label, args⟩
    cases label with
    | exit =>
      cases args with
      | cons value tail => cases tail; rfl
    | header =>
      obtain ⟨next, step, actual⟩ := header_eval rows input args
      rw [Rows.runFrom, step, Option.bind_some, ih]
      change (lower g).runFrom evalOp fuel input next =
        (lower g).runBlock evalOp input (fuel + 1) ((lower g).block .header) (args.append input)
      rw [Cfg.runBlock, actual]
      rfl

theorem run_eq (rows : Rows g) (input : Env Γ) (fuel : Nat) :
    rows.run input fuel = (lower g).run evalOp fuel input := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [Rows.run, runFrom_eq, Cfg.run, Cfg.runBlock, entry_eval rows]
    rfl

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi.ExecutionProofs
