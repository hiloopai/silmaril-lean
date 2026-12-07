module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Converter

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter

open TypedBranch.Skeleton
open TypedBranch.GuardBinding.Semantics.Decision (wireName minName maxName)

/-- The exact standalone converter is the identity on a specified in-range
Common payload, under one interpretation satisfying these four roots. -/
theorem return_of_read {c : Capture} {s : Names} {rval : String} (k : Checked c s rval)
    (v : ReturnJoin.Valuation) (aid : Nat) (z : Int)
    (event : PointerSupport.Semantics.eventId (wireName s.event) = some aid)
    (read : v.rf.rval aid = .base (.integer (.specified z)))
    (lo : v.rf.guard.int (wireName minName) ≤ z) (hi : z ≤ v.rf.guard.int (wireName maxName))
    (commonTrue : ev rval v c k.roots.common = some (.bool true))
    (bindTrue : ev rval v c k.roots.bind = some (.bool true))
    (unpackTrue : ev rval v c k.unpack = some (.bool true))
    (returnTrue : ev rval v c k.roots.ret = some (.bool true)) :
    ev rval v c c.ret = some (.loadedInt (.specified z)) :=
  return_of_read_proof k v aid z event read lo hi commonTrue bindTrue unpackTrue returnTrue

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter
