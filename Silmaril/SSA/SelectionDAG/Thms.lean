module

public import Silmaril.SSA.SelectionDAG.Defs
public import Silmaril.SSA.Selection.Thms
import Silmaril.Proofs.SSA.SelectionDAG.Lower

public section
namespace Silmaril.SSA.SelectionDAG
open Selection

/-- Doubling a shared producer by shifting preserves all 32 bits. -/
theorem Op.eval_select (op : Op) (v : Regs) : MachineOp.eval v op.select = Op.eval v op :=
  Proofs.SSA.SelectionDAG.eval_select op v

/-- Removing a repeated operand preserves every per-producer requirement. -/
theorem Op.inputs_select (op : Op) (ok : Nat → Bool) :
    (MachineOp.inputs op.select).all ok = (Op.inputs op).all ok :=
  Proofs.SSA.SelectionDAG.inputs_select op ok

/-- Selection preserves every result number and its type. -/
theorem DAG.result_select (d : DAG Op) (producer port : Nat) :
    d.select.result? producer port = d.result? producer port :=
  Proofs.SSA.SelectionDAG.result_select d producer port

/-- Selection preserves and reflects dependency, chain and glue checks. -/
theorem DAG.valid_select (d : DAG Op) : selected.check d.select = source.check d :=
  Proofs.SSA.SelectionDAG.valid_select d

/-- Agreement includes rejection and the entire outgoing register file. -/
theorem DAG.execute_select (d : DAG Op) (s : Regs) : execute d.select s = eval d s :=
  Proofs.SSA.SelectionDAG.execute_select d s

theorem valid_select (g : CFG (DAG Op)) :
    CFG.valid selected.check (CFG.lower DAG.select g) = CFG.valid source.check g :=
  CFG.valid_lower _ _ _ DAG.valid_select g

/-- The same block labels, successor packets, return values and stuck steps. -/
theorem driver_select (g : CFG (DAG Op)) :
    CFG.driver execute (CFG.lower DAG.select g) = CFG.driver eval g :=
  CFG.driver_lower _ _ _ DAG.execute_select g

theorem run_select (g : CFG (DAG Op)) (fuel pc : Nat) (s : Regs) :
    (CFG.driver execute (CFG.lower DAG.select g)).run fuel (pc, s) =
      (CFG.driver eval g).run fuel (pc, s) := by
  rw [driver_select]

end Silmaril.SSA.SelectionDAG
