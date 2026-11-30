module

import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Regression

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)
open Values (Facts)
open Values.Successors (TaggedLabel)

private inductive Label : List Width → Type where
  | loop : Label [i1]
  deriving DecidableEq

private instance : DecidableEq (Target Label) := inferInstance

-- Entry sends 1. Both backedge occurrences send 0 to the same block.
private def cfg : Cfg TargetOp Label [] [] where
  entry := .letOp (.original (.constant (w := i1) 1)) .nil
    (.terminator (.br ⟨.loop, .cons .here .nil⟩))
  block
    | .loop => .letOp (.original (.constant (w := i1) 0)) .nil
        (.terminator (.condBr (.there .here) ⟨.loop, .cons .here .nil⟩ ⟨.loop, .cons .here .nil⟩))

private def target : Target Label := ⟨[i1], .loop⟩
private def blocks : List (Target Label) := [target]
private def seed : Facts [] := ⊥

private def state : State Label [] where
  marked := fun _ => true
  recorded := fun
    | none, slot => slot == .jump
    | some _, slot => slot == .onTrue || slot == .onFalse
  entryFacts := seed
  arguments := fun _ _ _ => ⊤

private theorem checked : Dominance.checkClosed cfg blocks = true := by decide

private theorem post : step cfg evalOp blocks seed state ≤ state := by
  refine ⟨(fun _ => Bool.le_true _), ?_, le_rfl, ?_⟩
  · rintro (_ | target) slot
    · cases slot <;> decide
    · obtain ⟨_, label⟩ := target
      cases label
      cases slot <;> decide
  · intro _ _ _
    exact le_top

private theorem closed : Closed cfg evalOp blocks state := closed_of_step_le checked post

private theorem seedCovered : Values.Covers seed (.nil : Env []) := fun name => nomatch name

private theorem entryCovered : Values.Covers state.entryFacts (.nil : Env []) :=
  entry_covers_of_step_le post seedCovered

private def one : Frame Label := ⟨.loop, .cons 1 .nil⟩
private def zero : Frame Label := ⟨.loop, .cons 0 .nil⟩
private def tagged (slot : EdgeSlot) : Frame (TaggedLabel Label) := ⟨(slot, .loop), zero.args⟩

private theorem oneArrived : Arrives (Execution.evalAt cfg evalOp .nil) 1 (some one) := .next .entry rfl
private theorem zeroArrived : Arrives (Execution.evalAt cfg evalOp .nil) 2 (some zero) := .next oneArrived rfl
private theorem zeroRevisited : Arrives (Execution.evalAt cfg evalOp .nil) 3 (some zero) := .next zeroArrived rfl

example : (step cfg evalOp blocks seed state).arguments target i1 .here = ⊤ := rfl

example : (Execution.runPrefix cfg evalOp 4 .nil).visited = [none, some target, some target, some target] := rfl

example : FrameCovered state blocks .nil (some zero) :=
  arrives_sound_of_step_le checked post seedCovered zeroRevisited

-- The two steps produce identical frames. The concrete guard still selects different slots.
example : ∃ packet, packetAt cfg evalOp state (some target) .onTrue = some packet ∧
    state.recorded (some target) .onTrue = true ∧ packet.Covers zero ∧
    FrameCovered state blocks .nil (some zero) :=
  traversed_sound closed entryCovered oneArrived
    (show evalAtWithSlot cfg evalOp .nil (some one) = .inl (tagged .onTrue) from rfl)

example : ∃ packet, packetAt cfg evalOp state (some target) .onFalse = some packet ∧
    state.recorded (some target) .onFalse = true ∧ packet.Covers zero ∧
    FrameCovered state blocks .nil (some zero) :=
  traversed_sound closed entryCovered zeroArrived
    (show evalAtWithSlot cfg evalOp .nil (some zero) = .inl (tagged .onFalse) from rfl)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Regression
