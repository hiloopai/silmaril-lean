module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Thms
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Thms
import Silmaril.SSA.SeaOfNodes.GCM.Dominance.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Paths

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable [DecidableEq (Target Label)]
variable {cfg : Cfg Op Label Input Result} {blocks : List (Target Label)}
variable {evalOp : Eval Op} {input : Env Input} {fuel : Nat}

/-- Every index naming a block evaluated in the concrete prefix is marked. -/
theorem solve_eq_true_of_mem_runPrefix (checked : Dominance.checkClosed cfg blocks = true)
    {i : Ix blocks} (visited : i.toBlockId ∈ (Execution.runPrefix cfg evalOp fuel input).visited) :
    solve cfg blocks i = true :=
  (solve_eq_true_iff_reachable checked rfl).mpr (Execution.reachable_of_mem_runPrefix visited)

/-- Every visit has a marked index in the checked inventory. -/
theorem exists_marked_index_of_mem_runPrefix (checked : Dominance.checkClosed cfg blocks = true)
    {b : BlockId Label} (visited : b ∈ (Execution.runPrefix cfg evalOp fuel input).visited) :
    ∃ i : Ix blocks, i.toBlockId = b ∧ solve cfg blocks i = true := by
  obtain ⟨past, path⟩ := Execution.reachable_of_mem_runPrefix visited
  obtain ⟨i, identity⟩ := Proofs.index_of_mem_vertices (Dominance.path_endpoint_mem checked path)
  exact ⟨i, identity, (solve_eq_true_iff_reachable checked identity).mpr ⟨past, path⟩⟩

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability
