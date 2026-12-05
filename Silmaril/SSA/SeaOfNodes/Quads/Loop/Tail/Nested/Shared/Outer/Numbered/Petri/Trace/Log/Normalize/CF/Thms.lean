module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Execution

/-! Compare typed packets of the original flat log to emitted CF and Φ. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open Silmaril.MLIR.Arith (Width)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Blocks (Bank)
open RVSDG.NestedTheta.Petri (finished pending)

variable {regs : List (ValueSort Width)} {out : ValueSort Width} {size : Nat}
variable {src : Source Op regs out size} {entry : Fin size} (p : Program src entry)
variable (input : Bank (regs := regs) model)

theorem originalObservations_eq {roots : List (RootMark p)} {checked : Complete p input (normalize p roots)}
    (success : scanNormalized p input roots = some checked) :
    originalObservations p roots = checked.observations p input :=
  Normalize.CF.Proofs.normalized_rows p input success

/-- The first observed activation uses the preheader bank. Each subsequent
activation uses the full feedback bank of the preceding one. -/
theorem originalObservations_order (roots : List (RootMark p)) (legal : FireComplete p input roots) :
    ((originalObservations p roots).head?.map Observation.old =
      some (entryBank (src := src) (entry := entry) input)) ∧
      List.IsChain (fun previous next => previous.restarts = true ∧ previous.next = next.old)
        (originalObservations p roots) :=
  Normalize.CF.Proofs.original_order p input roots legal

/-- Start from an arbitrary finite legal completion of the actual
coloured graph. Read the ordered full banks from the original θ history,
compare each selected positional row, latch slot and successor frame, and read the CF
result at the visit budget derived from the recovered activation count. -/
theorem original_cf (roots : List (RootMark p)) (legal : FireComplete p input roots)
    (inner : Shared.MLIR.CF.InnerPhi.Rows p.toRoutes) (outer : MLIR.CF.Phi.Rows p) :
    ∃ result, finished semantics (emitted p) input PUnit.unit
        (roots.getLastD (pending semantics (emitted p))) = some result ∧
      (MLIR.CF.lower p).run evalOp (sourceVisits p model (originalObservations p roots).length input + 1)
        (encodeValues input) = some (encodeValues (ins := [out]) result) ∧
      ∀ seen ∈ originalObservations p roots,
        seen.Agrees p input inner outer ∧ cfLatchOccurrence p input seen.old = some (latchOccurrence p seen) :=
  Normalize.CF.Proofs.original_cf p input roots legal inner outer

/-- Firing order can vary at a fixed input, while these ordered typed
activation observations agree across complete logs. -/
theorem originalObservations_same {left right : List (RootMark p)} (first : FireComplete p input left)
    (second : FireComplete p input right) :
    originalObservations p left = originalObservations p right :=
  Normalize.CF.Proofs.same_observations p input first second

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log
