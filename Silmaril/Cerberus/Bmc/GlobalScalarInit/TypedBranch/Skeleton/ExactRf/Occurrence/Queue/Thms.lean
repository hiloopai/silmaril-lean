module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Occurrence.Queue.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.CommonRvalQueue

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue

/-- Given the ordered emitted rows and the exact preceding Common block
lengths, the computed position contains the root for that read's operand in
the assembled queue. Neither the allocator nor the pinned queue construction
is assumed to equal this model without external evidence. -/
theorem rvalAt {α : Type} {mode : Bool} {rows : List Row} {aid slot : Nat} {row : Row}
    (memPrefix : List α) (blocks : List (List α)) (rval : Row → α) (suffix : List α)
    (counts : blocks.map List.length = beforeRvalCounts mode rows)
    (find : (reads rows).find? (·.id == aid) = some row)
    (atSlot : rvalSlot mode rows aid = some slot) :
    (assemble memPrefix blocks rows rval suffix)[memPrefix.length + slot]? = some (rval row) :=
  assemblyProof memPrefix blocks rval suffix counts find atSlot

/-- Specialize the splice to scalar loaded integers. `operand` supplies the
already allocated expression; no fresh symbol or Z3 suffix is constructed. -/
theorem scalarRvalAt {mode : Bool} {rows : List Row} {aid slot : Nat} {row : Row}
    (memPrefix : List Tree) (blocks : List (List Tree)) (operand : Row → Tree) (suffix : List Tree)
    (counts : blocks.map List.length = beforeRvalCounts mode rows)
    (find : (reads rows).find? (·.id == aid) = some row)
    (atSlot : rvalSlot mode rows aid = some slot) :
    (assemble memPrefix blocks rows
      (fun r => scalarRvalRoot (ctor event (PointerSupport.eventName r.id)) (operand r))
      suffix)[memPrefix.length + slot]? =
      some (scalarRvalRoot (ctor event (PointerSupport.eventName row.id)) (operand row)) :=
  rvalAt memPrefix blocks _ suffix counts find atSlot

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue
