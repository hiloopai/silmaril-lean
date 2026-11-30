module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Proofs

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block Cfg Edge Frame Terminator)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)
open Values.Successors (TaggedLabel eraseSlot evalWithSlot tagEdge tagTerminator)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {evalOp : Eval Op}

theorem rewriteBlock_none {Γ : List Width} (block : Block Op Label Γ Result) :
    rewriteBlock none block = (block, id) := by
  induction block with
  | terminator term => cases term <;> rfl
  | letOp op operands rest ih => simp only [rewriteBlock, ih]

private def armSlot : Bool → EdgeSlot
  | true => .onTrue
  | false => .onFalse

/-- The concrete bit identifies a recorded slot. An exclusive record determines the bit. -/
private theorem guard_eq_of_recorded {recorded : EdgeSlot → Bool} {guard arm : Bool}
    (chosen : exclusiveArm recorded = some arm) (taken : recorded (armSlot guard) = true) :
    guard = arm := by
  cases yes : recorded .onTrue <;> cases no : recorded .onFalse <;>
    simp only [exclusiveArm, yes, no, Option.some.injEq, reduceCtorEq] at chosen
  all_goals
    subst arm
    cases guard <;> simp_all [armSlot]

private theorem terminator_lockstep {Γ : List Width} (term : Terminator Label Result Γ)
    (env : Env Γ) (recorded : EdgeSlot → Bool)
    (sound : ∀ frame, (tagTerminator term).eval env = .inl frame → recorded frame.label.1 = true) :
    let rewritten := rewriteTerminator (exclusiveArm recorded) term
    Sum.map (restoreSlot rewritten.2) id ((tagTerminator rewritten.1).eval env) =
      (tagTerminator term).eval env := by
  dsimp only
  cases term with
  | br edge => rfl
  | ret values => rfl
  | condBr test yes no =>
    have guardRecorded : recorded (armSlot ((env.get test).getLsbD 0)) = true := by
      cases guard : (env.get test).getLsbD 0 with
      | false =>
        exact sound ((tagEdge .onFalse no).eval env) (by simp [tagTerminator, Terminator.eval, guard])
      | true =>
        exact sound ((tagEdge .onTrue yes).eval env) (by simp [tagTerminator, Terminator.eval, guard])
    cases selected : exclusiveArm recorded with
    | none =>
      cases guard : (env.get test).getLsbD 0 <;>
        simp [rewriteTerminator, tagTerminator, Terminator.eval, guard, restoreSlot, Edge.eval, tagEdge]
    | some arm =>
      have guard := guard_eq_of_recorded selected guardRecorded
      cases arm <;>
        simp [rewriteTerminator, tagTerminator, Terminator.eval, guard, restoreSlot, Edge.eval, tagEdge]

private theorem block_lockstep {Γ : List Width} (block : Block Op Label Γ Result)
    (env : Env Γ) (recorded : EdgeSlot → Bool)
    (sound : ∀ frame, evalWithSlot evalOp block env = .inl frame → recorded frame.label.1 = true) :
    let rewritten := rewriteBlock (exclusiveArm recorded) block
    Sum.map (restoreSlot rewritten.2) id (evalWithSlot evalOp rewritten.1 env) =
      evalWithSlot evalOp block env := by
  induction block with
  | terminator term => exact terminator_lockstep term env recorded sound
  | letOp op operands rest ih =>
    exact ih (.cons (evalOp op (operands.eval env)) env) sound

variable [DecidableEq (Target Label)] {cfg : Cfg Op Label Input Result} {blocks : List (Target Label)}
variable {seed : Facts Input} {output : Rewrite Op Label Input Result} {input : Env Input}

theorem evalAtWithSlot_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) {count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    Sum.map (restoreSlot (output.originalSlot (Execution.blockId current))) id
      (evalAtWithSlot output.cfg evalOp input current) = evalAtWithSlot cfg evalOp input current := by
  unfold pruneChecked at checked
  cases solved : Solver.solveChecked cfg evalOp blocks seed with
  | none => simp [solved] at checked
  | some state =>
    simp only [solved, Option.map_some, Option.some.injEq] at checked
    subst output
    obtain ⟨closed, rfl⟩ := Solver.solveChecked_eq_some_iff.mp solved
    have sound (frame : Frame (TaggedLabel Label))
        (taken : evalAtWithSlot cfg evalOp input current = .inl frame) :
        (Solver.solve cfg evalOp blocks seed).recorded (Execution.blockId current) frame.label.1 = true := by
      obtain ⟨_, _, recorded, _, _⟩ := Solver.solve_traversed_sound closed covered arrival taken
      exact recorded
    cases current with
    | none => exact block_lockstep cfg.entry input _ sound
    | some frame => exact block_lockstep (cfg.block frame.label) (frame.args.append input) _ sound

theorem evalAt_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) {count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    Execution.evalAt output.cfg evalOp input current = Execution.evalAt cfg evalOp input current := by
  rw [← evalAtWithSlot_projects, ← evalAtWithSlot_projects (cfg := cfg),
    ← evalAtWithSlot_eq checked covered arrival]
  cases evalAtWithSlot output.cfg evalOp input current <;> rfl

private theorem runPrefixFrom_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) (fuel : Nat) {count : Nat} {current : Option (Frame Label)}
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    Execution.runPrefixFrom output.cfg evalOp input fuel current =
      Execution.runPrefixFrom cfg evalOp input fuel current := by
  induction fuel generalizing count current with
  | zero => rfl
  | succ fuel ih =>
    simp only [Execution.runPrefixFrom, evalAt_eq checked covered arrival]
    split
    · rename_i next taken
      rw [ih (arrival.next taken)]
    · rfl

theorem runPrefix_eq (checked : pruneChecked cfg evalOp blocks seed = some output)
    (covered : Values.Covers seed input) (fuel : Nat) :
    Execution.runPrefix output.cfg evalOp fuel input = Execution.runPrefix cfg evalOp fuel input :=
  runPrefixFrom_eq checked covered fuel .entry

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Proofs
