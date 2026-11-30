module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Thms

/-! # A diamond-then-loop CFG with one unreachable block

Entry branches to `left`/`right`, both join at `header`. `header` either
takes the backedge to `latch` and back, or exits. `dead` is a listed block
with no incoming edge at all. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.GCM

inductive Label : List Width → Type
  | left : Label [i1]
  | right : Label [i1]
  | header : Label [i1]
  | latch : Label [i1]
  | exit : Label [i1]
  | dead : Label []
  deriving DecidableEq

def target {params : List Width} (label : Label params) : Target Label := ⟨params, label⟩
def block {params : List Width} (label : Label params) : BlockId Label := some (target label)

def cfg : Cfg (fun _ _ => Unit) Label [i1] [i1] where
  entry := .terminator (.condBr .here ⟨.left, .cons .here .nil⟩ ⟨.right, .cons .here .nil⟩)
  block
    | .left | .right => .terminator (.br ⟨.header, .cons .here .nil⟩)
    | .header => .terminator (.condBr .here ⟨.latch, .cons .here .nil⟩ ⟨.exit, .cons .here .nil⟩)
    | .latch => .terminator (.condBr .here ⟨.header, .cons .here .nil⟩
        ⟨.header, .cons (.there .here) .nil⟩)
    | .dead => .terminator (.br ⟨.exit, .cons .here .nil⟩)
    | .exit => .terminator (.ret (.cons .here .nil))

/-- `dead` is last so it is the first index tried, with no bearing on
whether the equations mark it: nothing has an edge into it. -/
def blocks : List (Target Label) :=
  [target .left, target .right, target .header, target .latch, target .exit, target .dead]

instance : DecidableEq (Target Label) := inferInstance

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example
