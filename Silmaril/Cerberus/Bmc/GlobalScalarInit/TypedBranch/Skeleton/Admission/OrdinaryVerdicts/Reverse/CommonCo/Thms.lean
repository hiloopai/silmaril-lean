module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo

/-- The source clock checks imply evaluation of the exact indexed Common
clock roots on the same clock extension used by reverse MO. -/
theorem holds_of_check (x : Extension) (clock : V → Int) (ok : checkClocks x clock = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (linked : indexed c en = true) :
    Holds c (Mo.withClocks x clock) := commonCoRoots x clock ok c en linked

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo
