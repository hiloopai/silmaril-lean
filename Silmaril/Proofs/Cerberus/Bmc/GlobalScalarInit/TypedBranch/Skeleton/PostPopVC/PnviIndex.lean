module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.PnviIndex

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay

theorem direct (m : Model) (a b : SE) :
    eval m (pnviIndexLE a b) ↔ pnviAddrDenote m a ≤ pnviAddrDenote m b := Iff.rfl

theorem normLE (m : Model) (a b : SE) :
    eval m (pnviIndexBound "le" a b) ↔ eval m (pnviIndexLE a b) := by
  rw [direct]
  change pnviAddrDenote m a + -pnviAddrDenote m b ≤ 0 ↔ _
  omega

theorem normGE (m : Model) (a b : SE) :
    eval m (pnviIndexBound "ge" a b) ↔ eval m (pnviIndexLE b a) := by
  rw [direct]
  change 0 ≤ pnviAddrDenote m a + -pnviAddrDenote m b ↔ _
  omega

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.PnviIndex
