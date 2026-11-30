module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Execution.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.ExecutionProofs

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op evalOp model)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (Label Widths siteFrame)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

private theorem step_eq (rows : Rows p) (input : Env (Widths regs))
    (current : Frame (Label regs (.data result) 5)) :
    rows.step input current =
      ((lower p).block current.label).eval evalOp (fun term env => term.eval env) (current.args.append input) := by
  rcases current with ⟨label, args⟩
  cases label with
  | exit => rfl
  | site id =>
    simp only [Rows.step]
    split
    · rename_i taken
      subst id
      exact (rows.frame_eval (.feedback true) _).symm
    · split
      · rename_i taken
        subst id
        exact (rows.frame_eval (.feedback false) _).symm
      · rfl

theorem runFrom_eq (rows : Rows p) (input : Env (Widths regs)) (fuel : Nat)
    (current : Frame (Label regs (.data result) 5)) :
    rows.runFrom input fuel current = (lower p).runFrom evalOp fuel input current := by
  induction fuel generalizing current with
  | zero => rfl
  | succ fuel ih =>
    rw [Rows.runFrom, Cfg.runFrom, Cfg.runBlock, step_eq]
    cases ((lower p).block current.label).eval evalOp (fun term env => term.eval env) (current.args.append input) with
    | inl next => exact ih next
    | inr out => rfl

theorem run_eq (rows : Rows p) (input : Env (Widths regs)) (fuel : Nat) :
    rows.run input fuel = (lower p).run evalOp fuel input := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have entry := rows.frame_eval .entry input
    change (lower p).entry.eval evalOp (fun term env => term.eval env) input = _ at entry
    rw [Rows.run, runFrom_eq, Cfg.run, Cfg.runBlock, entry]
    rfl

private theorem step_feedback (rows : Rows p) (input bank : Bank (regs := regs) model) (side : Bool) :
    rows.step (encodeValues input) (siteFrame (feedbackBlock side) bank) =
      .inl (siteFrame 1 ((p.feedback side).eval model bank)) := by
  have frame := rows.feedback_bank side input bank
  cases side <;> exact congrArg Sum.inl frame

theorem runFrom_dispatch (rows : Rows p) (input bank : Bank (regs := regs) model) (fuel : Nat) :
    rows.runFrom (encodeValues input) (fuel + 2) (siteFrame 2 bank) =
      rows.runFrom (encodeValues input) fuel
        (siteFrame 1 ((p.feedback (bank.get p.select).down).eval model bank)) := by
  have dispatch := step_eq rows (encodeValues input) (siteFrame 2 bank)
  change rows.step (encodeValues input) (siteFrame 2 bank) =
    ((lower p).block (.site 2)).eval evalOp (fun term env => term.eval env)
      ((encodeValues bank).append (encodeValues input)) at dispatch
  rw [Rows.runFrom, dispatch.trans (CF.dispatch_frame p input bank)]
  change rows.runFrom (encodeValues input) (fuel + 1) (siteFrame (feedbackBlock (bank.get p.select).down) bank) = _
  rw [Rows.runFrom, step_feedback]

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.ExecutionProofs
