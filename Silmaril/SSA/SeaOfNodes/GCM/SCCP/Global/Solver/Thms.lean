module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Rank
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Iteration

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Values (Facts)
open Values.Successors (TaggedLabel eraseSlot)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {blocks : List (Target Label)}

theorem rank_le_budget (state : State Label Input) : rank blocks state ≤ budget blocks Input :=
  Proofs.rank_le_budget state

/-- Strict ascent of supported states strictly raises the finite rank. -/
theorem rank_strict {a b : State Label Input} (ha : Supported blocks a) (hb : Supported blocks b)
    (le : a ≤ b) (ne : a ≠ b) : rank blocks a < rank blocks b :=
  Proofs.rank_strict ha hb le ne

theorem initial_supported : Supported blocks (initial : State Label Input) :=
  Proofs.initial_supported

variable [DecidableEq (Target Label)] {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {seed : Facts Input}

theorem step_supported (state : State Label Input) : Supported blocks (step cfg evalOp blocks seed state) :=
  Proofs.step_supported state

/-- The bounded iteration from the optimistic initial state is stable. -/
theorem solve_fixed : step cfg evalOp blocks seed (solve cfg evalOp blocks seed) = solve cfg evalOp blocks seed :=
  Proofs.solve_fixed

theorem solve_supported : Supported blocks (solve cfg evalOp blocks seed) :=
  solve_fixed (cfg := cfg) (evalOp := evalOp) (seed := seed) ▸ step_supported (solve cfg evalOp blocks seed)

theorem solve_post : step cfg evalOp blocks seed (solve cfg evalOp blocks seed) ≤ solve cfg evalOp blocks seed := by
  rw [solve_fixed]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem solve_entryFacts : (solve cfg evalOp blocks seed).entryFacts = seed :=
  congrArg State.entryFacts (solve_fixed (cfg := cfg) (evalOp := evalOp) (seed := seed)).symm

/-- The computed solution lies below every supported post-fixpoint. -/
theorem solve_le {upper : State Label Input} (supported : Supported blocks upper)
    (post : step cfg evalOp blocks seed upper ≤ upper) : solve cfg evalOp blocks seed ≤ upper :=
  Proofs.solve_le supported post

theorem solveChecked_eq_some_iff {state : State Label Input} :
    solveChecked cfg evalOp blocks seed = some state ↔
      Dominance.checkClosed cfg blocks = true ∧ solve cfg evalOp blocks seed = state := by
  cases h : Dominance.checkClosed cfg blocks <;> simp [solveChecked, h]

theorem solve_closed (checked : Dominance.checkClosed cfg blocks = true) :
    Closed cfg evalOp blocks (solve cfg evalOp blocks seed) :=
  closed_of_step_le checked solve_post

variable {input : Env Input} {count : Nat} {current : Option (Frame Label)}

theorem solve_arrives_sound (checked : Dominance.checkClosed cfg blocks = true) (covered : Values.Covers seed input)
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current) :
    FrameCovered (solve cfg evalOp blocks seed) blocks input current :=
  arrives_sound_of_step_le checked solve_post covered arrival

/-- The solver records the concrete slot, and both its packet and the
joined arguments cover the next frame. -/
theorem solve_traversed_sound (checked : Dominance.checkClosed cfg blocks = true) (covered : Values.Covers seed input)
    (arrival : Arrives (Execution.evalAt cfg evalOp input) count current)
    {tagged : Frame (TaggedLabel Label)} (taken : evalAtWithSlot cfg evalOp input current = .inl tagged) :
    ∃ packet, packetAt cfg evalOp (solve cfg evalOp blocks seed) (Execution.blockId current) tagged.label.1 =
        some packet ∧
      (solve cfg evalOp blocks seed).recorded (Execution.blockId current) tagged.label.1 = true ∧
      packet.Covers (eraseSlot tagged) ∧ FrameCovered (solve cfg evalOp blocks seed) blocks input (some (eraseSlot tagged)) :=
  traversed_sound (solve_closed checked) (entry_covers_of_step_le solve_post covered) arrival taken

theorem solve_runPrefix_sound (checked : Dominance.checkClosed cfg blocks = true) (covered : Values.Covers seed input)
    {fuel : Nat} {block : BlockId Label} (member : block ∈ (Execution.runPrefix cfg evalOp fuel input).visited) :
    ∃ n frame, Arrives (Execution.evalAt cfg evalOp input) n frame ∧ Execution.blockId frame = block ∧
      FrameCovered (solve cfg evalOp blocks seed) blocks input frame :=
  runPrefix_sound (solve_closed checked) (entry_covers_of_step_le solve_post covered) member

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver
