module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Defs

/-! Bounded execution with the three recovered header columns. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op evalOp)
open Tail.Diamond.MLIR.CF (Label Widths)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Frame)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

/-- The emitted dispatch supplies the next frame. At either feedback label,
evaluate that predecessor's recovered Φ column in its terminal environment. -/
def Rows.step (rows : Rows p) (input : Env (Widths regs)) (current : Frame (Label regs (.data result) 5)) :
    Frame (Label regs (.data result) 5) ⊕ Env [result] :=
  match current with
  | ⟨.site id, args⟩ =>
    if id = feedbackBlock true then .inl (rows.frame (.feedback true) (args.append input))
    else if id = feedbackBlock false then .inl (rows.frame (.feedback false) (args.append input))
    else ((lower p).block (.site id)).eval evalOp (fun term env => term.eval env) (args.append input)
  | ⟨.exit, args⟩ => ((lower p).block .exit).eval evalOp (fun term env => term.eval env) (args.append input)

/-- Each visit consumes one unit of CF block fuel, including dispatch,
feedback and the typed return block. -/
def Rows.runFrom (rows : Rows p) (input : Env (Widths regs)) :
    Nat → Frame (Label regs (.data result) 5) → Option (Env [result])
  | 0, _ => none
  | fuel + 1, current =>
    match rows.step input current with
    | .inl next => rows.runFrom input fuel next
    | .inr out => some out

/-- Execute the preheader and read the entry column with the first unit of fuel. -/
def Rows.run (rows : Rows p) (input : Env (Widths regs)) : Nat → Option (Env [result])
  | 0 => none
  | fuel + 1 => rows.runFrom input fuel (rows.frame .entry input)

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
