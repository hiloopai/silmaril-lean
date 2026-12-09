module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.Defs

/-! Read completed activations directly from the original θ marking history. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model)
open Silmaril.MLIR.Arith (Width)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Blocks (Bank)
open MLIR.CF.Phi (terminal terminalEnv)
open RVSDG.NestedTheta.Petri (finished)

variable {regs : List (ValueSort Width)} {out : ValueSort Width} {size : Nat}
variable {src : Source Op regs out size} {entry : Fin size} (p : Program src entry)

/-- Read the actual live activation once both its outer γ bank and its
complete latch packet are available. Pending and committed cells yield no row. -/
def readLatch (mark : ThetaMark p) : Option (Observation regs size) :=
  match mark.1 with
  | .waiting _ (old, body) =>
    (finished semantics (thetaBody p) old PUnit.unit body).bind fun packet =>
      (readOuter p old body).map fun outer =>
        ⟨old, p.outerEdgeOccurrence (MLIR.CF.Phi.arrivalSide (p := p) old),
          outer, feedback packet, nextBankOf packet⟩
  | _ => none

def originalObservations (roots : List (RootMark p)) : List (Observation regs size) :=
  (thetaChanges p roots).filterMap (readLatch p)

/-- The two ordered successor slots of the checked original latch. -/
def latchOccurrence (seen : Observation regs size) : Fin size × Fin 2 :=
  (p.latch, if seen.restarts then 0 else 1)

/-- Read the selected slot from the actual typed latch terminator and
its final local environment. The label is the original latch block. -/
def cfLatchOccurrence (input old : Bank (regs := regs) model) : Option (Fin size × Fin 2) :=
  let before := (src p.join).body.eval model (p.mergeBank model old (p.toControl.selected model old))
  let code := (MLIR.CF.lower p).block (.site p.latch)
  match (terminal code).2 with
  | .condBr test _ _ =>
    let env := terminalEnv code ((encodeValues before).append (encodeValues input))
    some (p.latch, if (env.get test).getLsbD 0 then 0 else 1)
  | _ => none

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log
