module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Proofs

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op evalOp)
open SeaOfNodes.Loop.MLIR.CF.Bank.Phi (terminal terminalEnv eval_terminal lowerCode_terminal_property
  operands_arguments)
open Tail.Diamond.MLIR.CF (Label Widths lowerBlock lowerTerminatorWith fullJump)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Edge)

variable {regs : List (ValueSort Width)} {result : Width} {Γ : List Width}
variable {p : Program Op regs (.data result)}

set_option backward.isDefEq.respectTransparency false

private theorem lowerBlock_jump (block : SourceBlock Op regs (.data result) 5)
    (scope : SeaOfNodes.MLIR.Lowering.Scope (SeaOfNodes.Diamond.dataPorts regs) [] Γ)
    (jump : block.terminator = .transfer (.jump 1)) :
    (headerArgs (terminal (lowerBlock block scope)).2).isSome = true := by
  unfold lowerBlock Tail.Diamond.MLIR.CF.lowerBlockWith
  apply lowerCode_terminal_property (property := fun term => (headerArgs term).isSome = true)
  intro _ final
  rw [jump]
  simp [lowerTerminatorWith, Tail.Diamond.MLIR.CF.lowerDestinationWith, fullJump, headerArgs]

private theorem incoming_present (p : Program Op regs (.data result)) (arrival : Incoming) :
    (incoming p arrival).isSome = true := by
  cases arrival with
  | entry => exact lowerBlock_jump (p.source 0) _ rfl
  | feedback side =>
    apply lowerBlock_jump (p.source (feedbackBlock side))
    cases side <;> rfl

theorem readRows_exists (p : Program Op regs (.data result)) : ∃ rows, readRows p = some rows := by
  simp only [readRows, incoming_present, and_self, dite_true]
  exact ⟨_, rfl⟩

theorem sourceBlock_injective : Function.Injective sourceBlock := by
  intro left right same
  cases left with
  | entry =>
    cases right with
    | entry => rfl
    | feedback side => cases side <;> contradiction
  | feedback side =>
    cases right with
    | entry => cases side <;> contradiction
    | feedback other => cases side <;> cases other <;> first | rfl | contradiction

theorem edge_is_actual (rows : Rows p) (arrival : Incoming) :
    (terminal (predecessor p arrival)).2 = .br (rows.edge arrival) := by
  have checked := rows.checked arrival
  unfold incoming at checked
  cases viewed : (terminal (predecessor p arrival)).2 with
  | ret values => simp [viewed, headerArgs] at checked
  | condBr test yes no => simp [viewed, headerArgs] at checked
  | br edge =>
    rcases edge with ⟨label, args⟩
    cases label with
    | exit => simp [viewed, headerArgs] at checked
    | site id =>
      have values : (if id = 1 then some args else none) = some (rows.operands arrival) := by
        simpa only [viewed, headerArgs] using checked
      split at values
      · rename_i same
        subst id
        cases Option.some.inj values
        change Silmaril.MLIR.CF.Terminator.br _ = .br
          (⟨.site 1, SeaOfNodes.Loop.MLIR.CF.Bank.Phi.operands
            (SeaOfNodes.Loop.MLIR.CF.Bank.Phi.arguments (rows.operands arrival))⟩ :
            Edge (Label regs (.data result) 5) (Scope p arrival))
        rw [operands_arguments]
      · cases values

theorem frame_eval (rows : Rows p) (arrival : Incoming) (env : Env (inputScope (regs := regs) arrival)) :
    (predecessor p arrival).eval evalOp (fun term vals => term.eval vals) env = .inl (rows.frame arrival env) := by
  rw [eval_terminal, edge_is_actual rows]
  rfl

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Proofs
