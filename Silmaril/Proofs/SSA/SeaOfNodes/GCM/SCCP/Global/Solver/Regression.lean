module

import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs
meta import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Defs
meta import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs
meta import Mathlib.Data.Sigma.Basic

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Regression

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)
open Values (Facts)
open Values.Successors (TaggedLabel)

-- There are infinitely many labels but the checked inventory lists just label 0.
private inductive Label : List Width → Type where
  | loop (index : Nat) : Label [i1]
  deriving DecidableEq

private instance : DecidableEq (Target Label) := inferInstance

-- Entry forwards its input. Both parallel slots return to the current label
-- with 0, so a concrete seed of 1 takes the true slot and then the false slot.
private def cfg : Cfg TargetOp Label [i1] [] where
  entry := .terminator (.br ⟨.loop 0, .cons .here .nil⟩)
  block
    | .loop i => .letOp (.original (.constant (w := i1) 0)) .nil
        (.terminator (.condBr (.there .here) ⟨.loop i, .cons .here .nil⟩ ⟨.loop i, .cons .here .nil⟩))

private def target : Target Label := ⟨[i1], .loop 0⟩
private def outside : Target Label := ⟨[i1], .loop 1⟩
private def blocks : List (Target Label) := [target]
private def input : Env [i1] := .cons 1 .nil
private def seed : Facts [i1] := Values.ofEnv input
private def result : State Label [i1] := solve cfg evalOp blocks seed

private def after (n : Nat) : State Label [i1] :=
  (step cfg evalOp blocks seed)^[n] initial

private def slots (s : State Label [i1]) : Bool × Bool :=
  (s.recorded (some target) .onTrue, s.recorded (some target) .onFalse)

-- The first sweep marks entry and installs the seed. The second reaches the
-- loop with 1. The third joins 0 and 1, enabling the false slot on sweep four.
private theorem entrySeed : (after 0).entryFacts i1 .here = ⊥ ∧ (after 1).entryFacts i1 .here = .constant 1 := ⟨rfl, rfl⟩
private theorem loopMarked : (after 1).marked (some target) = false ∧ (after 2).marked (some target) = true := ⟨rfl, rfl⟩
private theorem firstLoopFacts : (after 2).arguments target i1 .here = .constant 1 ∧ slots (after 2) = (false, false) := ⟨rfl, rfl⟩
private theorem trueSlotThenJoin : (after 3).arguments target i1 .here = ⊤ ∧ slots (after 3) = (true, false) := ⟨rfl, rfl⟩
private theorem bothSlots : slots (after 4) = (true, true) ∧ slots result = (true, true) := ⟨rfl, rfl⟩
private theorem noLoopJump : result.recorded (some target) .jump = false := rfl
private theorem outsideBottom : result.marked (some outside) = false ∧ result.arguments outside i1 .here = ⊥ ∧
    result.recorded (some outside) .onTrue = false := ⟨rfl, rfl, rfl⟩

#guard (solveChecked cfg evalOp blocks seed).map slots == some (true, true)
#guard (solveChecked cfg evalOp [] seed).isNone

private theorem checked : Dominance.checkClosed cfg blocks = true := by decide

private theorem covered : Values.Covers seed input := fun _ => rfl

private def one : Frame Label := ⟨.loop 0, .cons 1 .nil⟩
private def zero : Frame Label := ⟨.loop 0, .cons 0 .nil⟩
private def tagged (slot : EdgeSlot) : Frame (TaggedLabel Label) := ⟨(slot, .loop 0), zero.args⟩

private theorem oneArrived : Arrives (Execution.evalAt cfg evalOp input) 1 (some one) :=
  .next .entry rfl

private theorem zeroArrived : Arrives (Execution.evalAt cfg evalOp input) 2 (some zero) :=
  .next oneArrived rfl

private theorem repeatedArrival : FrameCovered result blocks input (some zero) :=
  solve_arrives_sound checked covered (.next zeroArrived rfl)

private theorem trueOccurrence : ∃ packet, packetAt cfg evalOp result (some target) .onTrue = some packet ∧
    result.recorded (some target) .onTrue = true ∧ packet.Covers zero ∧
    FrameCovered result blocks input (some zero) :=
  solve_traversed_sound checked covered oneArrived
    (show evalAtWithSlot cfg evalOp input (some one) = .inl (tagged .onTrue) from rfl)

private theorem falseOccurrence : ∃ packet, packetAt cfg evalOp result (some target) .onFalse = some packet ∧
    result.recorded (some target) .onFalse = true ∧ packet.Covers zero ∧
    FrameCovered result blocks input (some zero) :=
  solve_traversed_sound checked covered zeroArrived
    (show evalAtWithSlot cfg evalOp input (some zero) = .inl (tagged .onFalse) from rfl)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Regression
