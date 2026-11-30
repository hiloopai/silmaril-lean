module

public import Silmaril.SSA.MLIR.Pure.Defs
public import Silmaril.Semantics.Dataflow.Flat.Defs

/-! Local constant facts for the pure typed CFG used by GCM. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values

open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.Pure (Eval Operands OpSignature)
open Silmaril.Semantics.Dataflow (Flat)

/-- The shared flat information order at one concrete word width. Bottom is
unseen, constants contain one word of exactly width `w`, and top is overdefined. -/
abbrev Fact (w : Width) := Flat (BitVec w.val)

/-- A pointwise assignment to typed SSA names in scope. -/
abbrev Facts (Γ : List Width) := (w : Width) → Var Γ w → Fact w

variable {Γ args : List Width} {w : Width} {Op : OpSignature}

/-- Every fact covers the concrete value of its name. An unseen fact covers
no value, so a covered concrete environment has evidence at every name. -/
def Covers (facts : Facts Γ) (env : Env Γ) : Prop :=
  ∀ {v} (name : Var Γ v), (facts v name).Covers (env.get name)

def ofEnv (env : Env Γ) : Facts Γ := fun _ name => .constant (env.get name)

/-- Read precisely the operand names in evaluator order. Gathering waits for
all operands, then evaluates constants or propagates overdefinition. -/
def gather (facts : Facts Γ) : {args : List Width} → Operands Γ args → Flat (Env args)
  | [], .nil => .constant .nil
  | _, .cons (w := v) name rest =>
    Flat.map₂ (Env.cons (w := v)) (facts v name) (gather facts rest)

/-- The result fact of one typed binding. An unmarked block contributes no
result evidence, even for a nullary operator. At a marked block, the shared
flat lifting evaluates the actual total primitive when every operand is exact. -/
def transfer (evalOp : Eval Op) (op : Op args w) (operands : Operands Γ args)
    (marked : Bool) (facts : Facts Γ) : Fact w :=
  if marked then Flat.map (evalOp op) (gather facts operands) else ⊥

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values
