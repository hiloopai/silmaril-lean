module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.RfWindow

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow

/-- Transport the two previously proved and reattached ExactRF roots,
checking each application against the actual shared interpretation. -/
theorem joint (v : ExactRf.Semantics.Valuation) (a : Algebra) (rf : ExactRf.Capture)
    (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (ok : check v a rf s en it = true) (source : ExactRf.Semantics.Holds v rf) : Holds a rf s en it :=
  replay v a rf s en it ok source

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow
