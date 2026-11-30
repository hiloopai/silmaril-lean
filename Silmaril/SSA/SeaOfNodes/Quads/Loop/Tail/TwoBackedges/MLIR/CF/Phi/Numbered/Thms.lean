module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Execution.Thms
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Numbered.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Numbered.Thms

/-! Finite return agreement for the original two-backedge quad loop. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Width)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

/-- The recovered Φ columns and the numbered lowering of the same program
return a fixed word from the same input bank with independent finite witnesses. -/
theorem Rows.returns_iff_numbered (rows : Rows p) (input : Bank (regs := regs) model)
    (value : Word result) :
    (∃ cfFuel, rows.run (encodeValues input) cfFuel = some (.cons value .nil)) ↔
      ∃ thetaBound, (Numbered.lower p).run (Join.model model) thetaBound input =
        some (.cons value .nil) :=
  (exists_congr fun fuel =>
    Iff.of_eq (congrArg (· = _) (rows.run_eq (encodeValues input) fuel))).trans
    ((CF.returns_iff p input value).trans (Numbered.returns_iff p model input value).symm)

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
