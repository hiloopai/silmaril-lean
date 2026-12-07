module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower

open Silmaril.Logic.Smt.Uflia (Model Term)

/-- Model-preserving typed elaboration of the selected reference. Both terms
read the same model operations by reduct. This is not an interpretation of
all assertions of the native later query. -/
theorem eval_reduct {p : LinkedPacket} (c : Checked p) (M : Model (ambient p)) :
    M.eval (elaborated c) = (M.reduct c.declarations.map).eval formula :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513.eval_reduct c M

/-- The elaborated term uses the checked heads and the standard Int order.
No assumption equating its truth with a separate model bit is needed. -/
theorem holds_order {p : LinkedPacket} (c : Checked p) (M : Model (ambient p)) :
    M.Holds (elaborated c) ↔ order c M :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513.holds_order c M

/-- The normalized lower term agrees syntactically with the earlier typed
interpretation when the five heads are mapped to the pinned PNVI signature. -/
theorem pnvi_term : Term.map toPnvi formula = bound .lower 0 :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Lower7513.pnvi_term

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower
