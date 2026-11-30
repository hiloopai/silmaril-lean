module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Numbered.Thms
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.SCCP.Dispatch.DeleteRoute.Bypass.Numbered.EntryGuard.Defs
public import Silmaril.SSA.RVSDG.NestedTheta.Petri.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Numbered.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.SCCP.Dispatch.DeleteRoute.Bypass.Numbered.EntryGuard.Petri.Thms
import Silmaril.SSA.RVSDG.NestedTheta.Petri.Thms

/-! Finite returns of the recovered Φ runner and the existing coloured nets. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort dataPorts)
open SeaOfNodes.Diamond.SCCP (Fact)
open SeaOfNodes.Loop.MLIR.CF (Op model)
open SeaOfNodes.Loop.SCCP (BankDecidableEq)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open SCCP.Dispatch.DeleteRoute.Bypass.Numbered (EntryGuard.Target EntryGuard.compile
  EntryGuard.Petri.compile_finishes_iff)
open RVSDG (Tuple)
open RVSDG.NestedTheta.Petri (Finishes finishes_iff)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Width)

variable {regs : List (ValueSort Width)} {result : Width} {p : Program Op regs (.data result)}

/-- A finite CF block budget returns the given word exactly when a finite
firing trace of the original numbered graph publishes its singleton packet. -/
theorem Rows.returns_iff_petri (rows : Rows p) (input : Bank (regs := regs) model)
    (word : Word result) :
    (∃ cfFuel, rows.run (encodeValues input) cfFuel = some (.cons word .nil)) ↔
      Finishes (Join.model model) (Numbered.lower p) input (.cons word .nil) :=
  (rows.returns_iff_numbered input word).trans
    (finishes_iff (Join.model model) (Numbered.lower p) input _).symm

/-- After successful compilation of the same source, the linked entry-guarded
net has exactly the Φ runner's finite returns on every concrete input bank.
In particular the input can select either child of the linked graph. -/
theorem Rows.returns_iff_linked_petri [BankDecidableEq Word (dataPorts regs)]
    {facts : Tuple (Fact Word) (dataPorts regs)} {target : EntryGuard.Target regs result}
    (rows : Rows p) (success : EntryGuard.compile p facts = .ok target)
    (input : Bank (regs := regs) model) (word : Word result) :
    (∃ cfFuel, rows.run (encodeValues input) cfFuel = some (.cons word .nil)) ↔
      Finishes (Join.model model) target.2 input (.cons word .nil) :=
  (rows.returns_iff_numbered input word).trans <|
    (Numbered.returns_iff p model input word).trans
      (EntryGuard.Petri.compile_finishes_iff success input word).symm

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
