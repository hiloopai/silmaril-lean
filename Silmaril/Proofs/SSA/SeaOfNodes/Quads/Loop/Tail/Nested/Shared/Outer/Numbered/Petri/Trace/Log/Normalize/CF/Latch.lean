module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Defs

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs

open SeaOfNodes.Diamond (ValueSort Dataflow)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp opcode TargetOp)
open SeaOfNodes.MLIR.Lowering (Scope lowerCode encodeValues valueWidth)
open Silmaril.MLIR.Arith (Width Env)
open Silmaril.MLIR.CF (Frame)
open Diamond.MLIR.CF (Label Widths siteFrame exitFrame)
open MLIR.CF.Phi (terminal terminalEnv)
open Blocks (Bank)

variable {regs : List (ValueSort Width)} {out : ValueSort Width} {size : Nat}
variable {src : Source Op regs out size} {entry : Fin size} (p : Program src entry)

private theorem block_eval {Γ : List Width}
    (code : Silmaril.MLIR.CF.Block TargetOp (Label regs out size) Γ [valueWidth out]) (env : Env Γ) :
    code.eval evalOp (fun t vals => t.eval vals) env = (terminal code).2.eval (terminalEnv code env) := by
  induction code with
  | terminator => rfl
  | letOp _ _ _ ih => exact ih _

private def targetSite {types : List Width} : Label regs out size types → Option (Fin size)
  | .site id => some id
  | .exit => none

private def hasTargets {Γ : List Width} (header : Fin size) :
    Silmaril.MLIR.CF.Terminator (Label regs out size) [valueWidth out] Γ → Prop
  | .condBr _ yes no => targetSite yes.label = some header ∧ targetSite no.label = none
  | _ => False

private theorem lower_targets {args past sigs Γ} (flow : Dataflow Op args past sigs)
    (scope : Scope args past Γ)
    (finish : ∀ {γ}, Scope args (RVSDG.extend past sigs) γ →
      Silmaril.MLIR.CF.Terminator (Label regs out size) [valueWidth out] γ)
    (ok : ∀ {γ} scope, hasTargets p.header (finish (γ := γ) scope)) :
    hasTargets p.header (terminal (lowerCode opcode flow scope finish)).2 := by
  induction flow generalizing Γ with
  | nil => exact ok scope
  | @cons _ _ _ sort _ _ _ ih => exact ih (scope.pushValue sort) finish ok

private theorem latch_targets :
    hasTargets p.header (terminal ((MLIR.CF.lower p).block (.site p.latch))).2 := by
  unfold MLIR.CF.lower Diamond.MLIR.CF.lowerSource
  simp only [Diamond.MLIR.CF.lowerBlock, Diamond.MLIR.CF.lowerBlockWith]
  apply lower_targets p
  intro _ scope
  rw [p.latchEdge]
  exact ⟨rfl, rfl⟩

theorem latch_occurrence (input : Bank (regs := regs) model) (seen : Observation regs size)
    (frame : MLIR.CF.latchSuccessor p input seen.old =
      .inl (if seen.restarts then siteFrame p.header seen.next else exitFrame (seen.next.get p.result))) :
    cfLatchOccurrence p input seen.old = some (latchOccurrence p seen) := by
  simp only [cfLatchOccurrence]
  unfold MLIR.CF.latchSuccessor at frame
  rw [block_eval] at frame
  generalize envEq : terminalEnv ((MLIR.CF.lower p).block (.site p.latch)) _ = env at frame ⊢
  have shape := latch_targets p
  generalize termEq : (terminal ((MLIR.CF.lower p).block (.site p.latch))).2 = term at shape frame ⊢
  cases term with
  | br | ret => cases shape
  | condBr test yes no =>
    have chosen := congrArg (Sum.elim (fun (next : Frame (Label regs out size)) =>
      targetSite next.label) (fun _ => none)) frame
    have guard : (env.get test).getLsbD 0 = seen.restarts := by
      cases cf : (env.get test).getLsbD 0 <;> cases petri : seen.restarts
      · rfl
      · simp only [Silmaril.MLIR.CF.Terminator.eval, cf, petri, Bool.false_eq_true, ite_false, ite_true] at chosen
        change targetSite no.label = some p.header at chosen
        cases shape.2.symm.trans chosen
      · simp only [Silmaril.MLIR.CF.Terminator.eval, cf, petri, Bool.false_eq_true, ite_false, ite_true] at chosen
        change targetSite yes.label = none at chosen
        cases shape.1.symm.trans chosen
      · rfl
    simp [latchOccurrence, guard]

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs
