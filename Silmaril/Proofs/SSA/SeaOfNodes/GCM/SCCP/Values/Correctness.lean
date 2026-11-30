module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Defs
public import Silmaril.Semantics.Dataflow.Flat.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Proofs

open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.Pure (Eval Operands OpSignature)
open Silmaril.Semantics.Dataflow (Flat)

variable {Γ args : List Width} {w : Width} {Op : OpSignature}

theorem gather_ofEnv (env : Env Γ) (operands : Operands Γ args) :
    gather (ofEnv env) operands = .constant (operands.eval env) := by
  induction operands with
  | nil => rfl
  | cons name rest ih => simp only [gather, ih, ofEnv, Flat.map₂, Operands.eval]

theorem gather_mono (operands : Operands Γ args) : Monotone (fun facts => gather facts operands) := by
  intro lhs rhs le
  induction operands with
  | nil => exact le_rfl
  | cons name rest ih => exact Flat.map₂_mono _ (le _ name) ih

theorem gather_covers (operands : Operands Γ args) {facts : Facts Γ} {env : Env Γ}
    (covered : Covers facts env) : (gather facts operands).Covers (operands.eval env) := by
  induction operands with
  | nil => rfl
  | cons name rest ih => exact Flat.map₂_covers _ (covered name) ih

theorem transfer_mono (evalOp : Eval Op) (op : Op args w) (operands : Operands Γ args) :
    Monotone (fun state : Bool × Facts Γ => transfer evalOp op operands state.1 state.2) := by
  rintro ⟨marked, lhs⟩ ⟨marked', rhs⟩ le
  cases marked with
  | false => exact bot_le
  | true =>
    have enabled : marked' = true := Bool.eq_true_of_true_le le.1
    subst marked'
    exact Flat.map_mono (evalOp op) (gather_mono operands le.2)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Proofs
