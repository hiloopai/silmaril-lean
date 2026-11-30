module

import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Regression

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Block)
open Silmaril.MLIR.Pure (Code Operands i1)
open Silmaril.Semantics.Dataflow (Flat)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)

private def i8 : Width := ⟨8, by decide⟩

private def compare : TargetOp [i8, i8] i1 := .ult i8

private def operands : Operands [i8, i8] [i8, i8] := .cons .here (.cons (.there .here) .nil)

private def smaller : Env [i8, i8] := .cons 3 (.cons 9 .nil)

private def larger : Env [i8, i8] := .cons 10 (.cons 9 .nil)

private def joined : Facts [i8, i8] := fun w name =>
  Flat.join (ofEnv smaller w name) (ofEnv larger w name)

private def pending : Facts [i8, i8] := fun _ name =>
  match name with
  | .here => ⊥
  | .there _ => ⊤

example : (height i8).bound = 2 := rfl

-- A conflict loses the first constant. The equal second coordinate is retained.
example : joined i8 .here = ⊤ := rfl
example : joined i8 (.there .here) = .constant 9 := rfl

-- The existing evaluator compares i8 inputs and produces a typed i1 result.
example : transfer evalOp compare operands true (ofEnv smaller) = .constant 1 :=
  transfer_exact evalOp compare operands (gather_ofEnv smaller operands)

example : transfer evalOp compare operands true (ofEnv larger) = .constant 0 := rfl
example : transfer evalOp compare operands true joined = ⊤ := rfl
example : transfer evalOp compare operands true pending = ⊥ := rfl

-- Unmarked code produces bottom even for an operation with no operands.
private def literal : TargetOp [] i8 := .original (.constant 7)

example : transfer evalOp literal .nil false pending = ⊥ := rfl
example : transfer evalOp literal .nil true pending = .constant 7 := rfl

private theorem joined_covers_smaller : Covers joined smaller :=
  fun name => Flat.join_covers (.inl (ofEnv_covers smaller name))

private def returnResult : Block TargetOp (fun _ => Empty) [i1, i8, i8] [i1] :=
  .terminator (.ret (.cons .here .nil))

-- Coverage applies to the word returned by the actual CF block evaluator.
example : (transfer evalOp compare operands true joined).Covers 1 ∧
    (Code.letOp compare operands returnResult).eval evalOp (fun term vals => term.eval vals) smaller =
      .inr (.cons 1 .nil) :=
  letOp_sound evalOp compare operands rfl joined_covers_smaller returnResult
    (fun term vals => term.eval vals)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Regression
