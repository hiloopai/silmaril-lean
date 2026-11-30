module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Correctness
import Silmaril.SSA.PhiView.Thms

/-! Exact occurrence-indexed Φ columns and their original CF transfers. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open SeaOfNodes.Loop.MLIR.CF.Bank.Phi (terminal)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (siteFrame)
open Silmaril.MLIR.Arith (Env Width)
open Blocks (Bank)

variable {regs : List (ValueSort Width)} {result : Width}
variable {p : Program Op regs (.data result)}

theorem readRows_exists (p : Program Op regs (.data result)) : ∃ rows, readRows p = some rows :=
  Proofs.readRows_exists p

/-- The one-slot predecessors of this emitted header have distinct source IDs. -/
theorem sourceBlock_injective : Function.Injective sourceBlock :=
  Proofs.sourceBlock_injective

theorem Rows.occurrence_injective (rows : Rows p) : Function.Injective rows.occurrence :=
  fun _ _ equal => congrArg PhiView.EdgeOcc.source equal

theorem Rows.blockArgs_roundtrip (rows : Rows p) : PhiView.toBlockArgs rows.view = rows.blockArgs :=
  PhiView.toBlockArgs_ofBlockArgs rows.blockArgs

/-- Readback preserves the entire actual unconditional edge in its original
scope, including the destination and the full ordered mixed-width bank. -/
theorem Rows.edge_is_actual (rows : Rows p) (arrival : Incoming) :
    (terminal (predecessor p arrival)).2 = .br (rows.edge arrival) :=
  Proofs.edge_is_actual rows arrival

theorem Rows.frame_eval (rows : Rows p) (arrival : Incoming) (env : Env (inputScope (regs := regs) arrival)) :
    (predecessor p arrival).eval evalOp (fun term vals => term.eval vals) env = .inl (rows.frame arrival env) :=
  Proofs.frame_eval rows arrival env

/-- Each recovered feedback column carries precisely that side's native
post-assignment bank to the common header. -/
theorem Rows.feedback_bank (rows : Rows p) (side : Bool) (input bank : Bank (regs := regs) model) :
    rows.frame (.feedback side) ((encodeValues bank).append (encodeValues input)) =
      siteFrame (out := .data result) (1 : Fin 5) ((p.feedback side).eval model bank) :=
  Sum.inl.inj ((rows.frame_eval (.feedback side) _).symm.trans (CF.feedback_frame p input side bank))

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
