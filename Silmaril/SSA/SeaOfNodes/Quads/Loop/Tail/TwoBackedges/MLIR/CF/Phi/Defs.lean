module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Defs

/-! Read the three header arrivals of the original emitted two-backedge loop. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op TargetOp)
open SeaOfNodes.Loop.MLIR.CF.Bank.Phi (Types arguments terminal terminalEnv)
open Tail.Diamond.MLIR.CF (Label Widths)
open Silmaril.MLIR.Arith (Env Prim Width)
open Silmaril.MLIR.CF (Block Edge Frame)
open Silmaril.MLIR.Pure (Operands)

variable {regs : List (ValueSort Width)} {result : Width} {Γ : List Width}

/-- Source block of each incoming occurrence. Each has one unconditional slot. -/
def sourceBlock : Incoming → Fin 5
  | .entry => 0
  | .feedback side => feedbackBlock side

abbrev inputScope : Incoming → List Width
  | .entry => Widths regs
  | .feedback _ => Widths regs ++ Widths regs

variable (p : Program Op regs (.data result))

def predecessor : (arrival : Incoming) →
    Block TargetOp (Label regs (.data result) 5) (inputScope (regs := regs) arrival) [result]
  | .entry => (lower p).entry
  | .feedback side => (lower p).block (.site (feedbackBlock side))

abbrev Scope (arrival : Incoming) := (terminal (predecessor p arrival)).1

/-- Read only an unconditional jump to the actual header label. -/
def headerArgs : Silmaril.MLIR.CF.Terminator (Label regs (.data result) 5) [result] Γ →
    Option (Operands Γ (Widths regs))
  | .br ⟨.site label, args⟩ => if label = 1 then some args else none
  | _ => none

def incoming (arrival : Incoming) : Option (Operands (Scope p arrival) (Widths regs)) :=
  headerArgs (terminal (predecessor p arrival)).2

structure Rows where
  operands : (arrival : Incoming) → Operands (Scope p arrival) (Widths regs)
  checked : ∀ arrival, incoming p arrival = some (operands arrival)

/-- Inspect entry and both feedback blocks without identifying their columns. -/
def readRows : Option (Rows p) :=
  if present : (incoming p .entry).isSome ∧ (incoming p (.feedback true)).isSome ∧
      (incoming p (.feedback false)).isSome then
    let found : (arrival : Incoming) → (incoming p arrival).isSome
      | .entry => present.1
      | .feedback true => present.2.1
      | .feedback false => present.2.2
    some ⟨fun arrival => (incoming p arrival).get (found arrival),
      fun arrival => (Option.some_get (found arrival)).symm⟩
  else none

variable {p}

def Rows.terminators (rows : Rows p) (arrival : Incoming) : Isotope.LambdaSSA.Terminator Prim :=
  .br 1 (PhiView.packTerm (arguments (rows.operands arrival)))

def Rows.typing (rows : Rows p) : PhiView.SourceTyping (τ := Silmaril.Ty Width) rows.terminators where
  context arrival := Types (Scope p arrival)
  cases _ := .jump

def Rows.blockArgs (rows : Rows p) : PhiView.BlockArgs rows.typing (fun _ => Types (Widths regs))
  | ⟨arrival, .jump⟩ => ⟨arguments (rows.operands arrival), rfl⟩

def Rows.view (rows : Rows p) : PhiView.View rows.typing (fun _ => Types (Widths regs)) :=
  PhiView.ofBlockArgs rows.blockArgs

def Rows.occurrence (rows : Rows p) (arrival : Incoming) : PhiView.EdgeOcc rows.terminators :=
  ⟨arrival, .jump⟩

/-- Read the selected Φ column back into the original typed CF edge. -/
def Rows.edge (rows : Rows p) (arrival : Incoming) : Edge (Label regs (.data result) 5) (Scope p arrival) :=
  ⟨.site 1, SeaOfNodes.Loop.MLIR.CF.Bank.Phi.operands
    ((PhiView.toBlockArgs rows.view (rows.occurrence arrival)).val)⟩

def Rows.frame (rows : Rows p) (arrival : Incoming) (env : Env (inputScope (regs := regs) arrival)) :
    Frame (Label regs (.data result) 5) :=
  (rows.edge arrival).eval (terminalEnv (predecessor p arrival) env)

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
