module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

/-! Bounded agreement of Φ-driven execution with the original emitted CF loop. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open SeaOfNodes.MLIR (sourceInputs)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Frame)

variable {Γ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

theorem Rows.enter_eval (rows : Rows g) (input : Env Γ) :
    (lower g).entry.eval evalOp (fun term env => term.eval env) input = .inl (rows.enter input) :=
  ExecutionProofs.entry_eval rows input

/-- At any typed header input, the Φ step and actual CF take the same
successor with the same ordered arguments, on either guard outcome. -/
theorem Rows.headerStep_eval (rows : Rows g) (input : Env Γ) (old : Env carried) :
    ∃ next, rows.headerStep? input old = some next ∧
      ((lower g).block .header).eval evalOp (fun term env => term.eval env) (old.append input) = .inl next :=
  ExecutionProofs.header_eval rows input old

theorem Rows.runFrom_eq (rows : Rows g) (input : Env Γ) (fuel : Nat) (frame : Frame (Label carried result)) :
    rows.runFrom input fuel frame = (lower g).runFrom evalOp fuel input frame :=
  ExecutionProofs.runFrom_eq rows input fuel frame

/-- The two executions agree at every raw CF block fuel, including exhaustion. -/
theorem Rows.run_eq (rows : Rows g) (input : Env Γ) (fuel : Nat) :
    rows.run input fuel = (lower g).run evalOp fuel input :=
  ExecutionProofs.run_eq rows input fuel

theorem Rows.run_backedges (rows : Rows g) (input : Env Γ) (budget : Nat) :
    rows.run input (budget + 3) =
      (g.evalBackedges model budget (sourceInputs input)).map (fun value => Env.cons value .nil) :=
  (rows.run_eq input _).trans (lower_run g input budget)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
