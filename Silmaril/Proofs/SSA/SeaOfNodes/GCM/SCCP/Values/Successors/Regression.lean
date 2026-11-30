module

import Silmaril.SSA.SeaOfNodes.GCM.Execution.Defs
import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Regression

open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)

private def i8 : Width := ⟨8, by decide⟩

private inductive Label : List Width → Type where
  | join : Label [i8, i1]
  | other : Label [i8, i1]
  deriving DecidableEq

private instance : DecidableEq (Target Label) := inferInstance

-- Two slots at the same source target the same block. Each carries a different
-- word and the same flag computed by the source's local literal binding.
private def fixture (test : Var [i1, i1, i8, i8] i1) : Cfg TargetOp Label [i1, i8, i8] [i8] where
  entry := .letOp (.original (.constant (w := i1) 1)) .nil
    (.terminator (.condBr test
      ⟨.join, .cons (.there (.there .here)) (.cons .here .nil)⟩
      ⟨.join, .cons (.there (.there (.there .here))) (.cons .here .nil)⟩))
  block
    | .join | .other => .terminator (.ret (.cons .here .nil))

private def cfg := fixture (.there .here)

private def payload : Env [i8, i8] := .cons 3 (.cons 9 .nil)

private def input (test : BitVec 1) : Env [i1, i8, i8] := .cons test payload

private def abstract : Facts [i1, i8, i8] := push ⊤ (ofEnv payload)

private def waiting : Facts [i1, i8, i8] := push ⊥ (ofEnv payload)

private theorem abstract_covers (test : BitVec 1) : Values.Covers abstract (input test) := by
  intro _ name
  cases name with
  | here => trivial
  | there name => exact ofEnv_covers payload name

private def target : Target Label := ⟨[i8, i1], .join⟩

private def frame (word : BitVec 8) : Frame Label := ⟨.join, .cons word (.cons 1 .nil)⟩

private def incoming (marked : Bool) (facts : Facts [i1, i8, i8]) : List (Option (Packet Label)) :=
  [.onTrue, .onFalse, .jump].map (transferBlock evalOp marked cfg.entry facts)

private theorem incoming_includes (slot : EdgeSlot) :
    transferBlock evalOp true cfg.entry abstract slot ∈ incoming true abstract :=
  List.mem_map.mpr ⟨slot, by cases slot <;> decide, rfl⟩

example : Execution.evalAt cfg evalOp (input 1) none = .inl (frame 3) := rfl
example : Execution.evalAt cfg evalOp (input 0) none = .inl (frame 9) := rfl

example : evalWithSlot evalOp cfg.entry (input 1) = .inl ⟨(.onTrue, .join), (frame 3).args⟩ := rfl
example : evalWithSlot evalOp cfg.entry (input 0) = .inl ⟨(.onFalse, .join), (frame 9).args⟩ := rfl

-- Joining both admitted packets loses the conflicting word and retains the flag.
example : joinIncoming target (incoming true abstract) i8 .here = ⊤ := rfl
example : joinIncoming target (incoming true abstract) i1 (.there .here) = .constant 1 := rfl

example : Values.Covers (joinIncoming target (incoming true abstract)) (frame 3).args :=
  joinIncoming_of_eval_branch evalOp cfg.entry (abstract_covers 1) incoming_includes
    (show Execution.evalAt cfg evalOp (input 1) none = .inl (frame 3) from rfl)

example : Values.Covers (joinIncoming target (incoming true abstract)) (frame 9).args :=
  joinIncoming_of_eval_branch evalOp cfg.entry (abstract_covers 0) incoming_includes
    (show Execution.evalAt cfg evalOp (input 0) none = .inl (frame 9) from rfl)

example : joinIncoming target (incoming true (ofEnv (input 1))) i8 .here = .constant 3 := rfl
example : joinIncoming target (incoming true waiting) i8 .here = ⊥ := rfl
example : joinIncoming target (incoming false abstract) i8 .here = ⊥ := rfl
example : joinIncoming (⟨[i8, i1], .other⟩ : Target Label) (incoming true abstract) i8 .here = ⊥ := rfl

-- Using the local literal as the guard makes the false slot infeasible for every input.
example {env : Env [i1, i8, i8]} {next : Frame (TaggedLabel Label)}
    (taken : evalWithSlot evalOp (fixture .here).entry env = .inl next) :
    next.label.1 ≠ .onFalse := by
  intro wrongSlot
  have covered : Values.Covers (fun _ _ => ⊤) env := fun _ => trivial
  obtain ⟨packet, admitted, _⟩ := transferBlock_sound evalOp (fixture .here).entry covered taken
  rw [wrongSlot] at admitted
  cases admitted

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Regression
