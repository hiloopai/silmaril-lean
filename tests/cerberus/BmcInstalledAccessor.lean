module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Skeleton.PostPopVC.TypedOr
open GuardBinding.Semantics (Valuation Loaded observe)
open Installed Replay

private def fallback : Replay.Model :=
  { carrier := fun _ => Unit, denote := fun _ _ => (), atom := fun _ => True,
    loaded := fun _ => .specified 0, integer := fun _ => 999, getUnspecifiedInt := fun _ => 0 }
private def valuation (l : Loaded) (n off : Int) : Valuation :=
  ⟨fun _ => false, fun _ => n, fun _ => l, fun _ => .other 1, fun _ => .other 2,
    fun _ => .bool, fun _ => .int, fun _ => off, fun _ => 0⟩
private def s : Slice := ⟨"xaa","xbb",17⟩

#guard observe (valuation (.specified 17) 17 (-9)) (lowerGet s) == some (.int 17)
#guard observe (valuation (.unspecified (.other 1)) 17 (-9)) (lowerGet s) == some (.int (-9))
#guard intDenote (realize (valuation (.unspecified (.other 1)) 17 (-9)) fallback)
  (getInt (scalar loadedSort s.loaded)) == -9
#guard intDenote (realize (valuation (.unspecified (.other 1)) 17 42) fallback)
  (getInt (scalar loadedSort s.loaded)) == 42
#guard observe (valuation (.specified 17) 18 (-9)) (lowerReadTerm s) == some (.bool false)
#guard observe (valuation (.specified 17) 17 (-9)) (lowerReadTerm s) == some (.bool true)
#guard observe (valuation (.unspecified (.other 1)) 18 (-9)) (lowerReadTerm s) == some (.bool true)
#guard observe (valuation (.unspecified (.other 1)) 18 (-9)) (lowerBindingTerm s) == some (.bool false)