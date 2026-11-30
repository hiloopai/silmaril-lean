module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values.Defs
public import Silmaril.Semantics.Dataflow.Flat.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Correctness

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.Pure (Code Eval Operands OpSignature)
open Silmaril.Semantics.Dataflow (Flat)
open Silmaril.Semantics.Dataflow.FiniteHeight (HeightBound)

variable {Γ args : List Width} {w : Width} {Op : OpSignature}

/-- At most two strict information increases at each width. -/
abbrev height (w : Width) : HeightBound (Fact w) := Flat.height (BitVec w.val)

theorem ofEnv_covers (env : Env Γ) : Covers (ofEnv env) env := fun _ => rfl

theorem gather_ofEnv (env : Env Γ) (operands : Operands Γ args) :
    gather (ofEnv env) operands = .constant (operands.eval env) :=
  Proofs.gather_ofEnv env operands

theorem gather_covers (operands : Operands Γ args) {facts : Facts Γ} {env : Env Γ}
    (covered : Covers facts env) : (gather facts operands).Covers (operands.eval env) :=
  Proofs.gather_covers operands covered

variable (evalOp : Eval Op) (op : Op args w) (operands : Operands Γ args)

theorem transfer_mono :
    Monotone (fun state : Bool × Facts Γ => transfer evalOp op operands state.1 state.2) :=
  Proofs.transfer_mono evalOp op operands

theorem transfer_unmarked (facts : Facts Γ) : transfer evalOp op operands false facts = ⊥ := rfl

theorem transfer_unseen {facts : Facts Γ} (unseen : gather facts operands = .bottom) :
    transfer evalOp op operands true facts = ⊥ := by
  simp [transfer, unseen, Flat.map]
  rfl

theorem transfer_exact {facts : Facts Γ} {inputs : Env args}
    (exactInputs : gather facts operands = .constant inputs) :
    transfer evalOp op operands true facts = .constant (evalOp op inputs) := by
  simp [transfer, exactInputs, Flat.map]

theorem transfer_overdefined {facts : Facts Γ} (unknown : gather facts operands = .overdefined) :
    transfer evalOp op operands true facts = ⊤ := by
  simp [transfer, unknown, Flat.map]
  rfl

/-- At an enabled binding with covered inputs, the result fact covers the
word produced by the same operand read and primitive evaluation as `Code.eval`. -/
theorem transfer_covers {marked : Bool} (enabled : marked = true)
    {facts : Facts Γ} {env : Env Γ} (covered : Covers facts env) :
    (transfer evalOp op operands marked facts).Covers (evalOp op (operands.eval env)) := by
  subst marked
  exact Flat.map_covers (evalOp op) (gather_covers operands covered)

/-- The continuation of an actual typed binding sees the covered result word
followed by the original environment, for any concrete terminator observation. -/
theorem letOp_sound {marked : Bool} (enabled : marked = true)
    {facts : Facts Γ} {env : Env Γ} (covered : Covers facts env)
    {Term : List Width → Type} {α : Type} (rest : Code Op Term (w :: Γ))
    (finish : ∀ {Δ}, Term Δ → Env Δ → α) :
    let result := evalOp op (operands.eval env)
    (transfer evalOp op operands marked facts).Covers result ∧
      (Code.letOp op operands rest).eval evalOp finish env = rest.eval evalOp finish (.cons result env) :=
  ⟨transfer_covers evalOp op operands enabled covered, rfl⟩

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Values
