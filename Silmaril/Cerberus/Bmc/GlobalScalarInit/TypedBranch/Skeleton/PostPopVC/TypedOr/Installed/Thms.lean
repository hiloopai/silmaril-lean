module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.InstalledAccessor

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed

open GuardBinding.Semantics (Valuation observe)
open Replay (intDenote loadedSort)
open Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

/-- Accessor interpretation agrees independently of the recognizer guard. -/
theorem accessor_agrees (v : Valuation) (m : Replay.Model) (s : Slice)
    (name : symbol s.loaded = true) :
    observe v (lowerGet s) = some (.int (intDenote (realize v m) (getInt (scalar loadedSort s.loaded)))) :=
  InstalledAccessor.accessor_agrees v m s name

/-- Ordered installed-input adequacy for slots 167 and 169, for every typed
valuation and arbitrary fallback outside this fragment. Not full `InputsHold`. -/
theorem slice_agrees {p : LinkedPacket} (b : Binding p) (v : Valuation) (m : Replay.Model) :
    SliceInputs p (realize v m) ↔
      observe v (lowerReadTerm b.slice) = some (.bool true) ∧
      observe v (lowerBindingTerm b.slice) = some (.bool true) :=
  InstalledAccessor.slice_agrees b v m

/-- The installed binding and accessor clause force one integer read. The
accessor's two applications also agree on the bound value. -/
theorem read_payload {p : LinkedPacket} (b : Binding p) (v : Valuation) (m : Replay.Model)
    (inputs : SliceInputs p (realize v m)) :
    v.int (smtName b.slice.read) = b.slice.payload ∧
    intDenote (realize v m) (getInt (scalar loadedSort b.slice.loaded)) = b.slice.payload ∧
    intDenote (realize v m) (getInt (specified b.slice.payload)) = b.slice.payload :=
  InstalledAccessor.read_payload b v m inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed
