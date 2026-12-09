module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr

/-- Satisfy the installed FR equations using the source selector and MO cells;
no truth premise about FR or defining equation for MO is assumed. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : checkSelector η inv = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (ok : indexed c en = true)
    (reads : checkReads c x = true) : Holds c x :=
  frRoots built (checkedSelector selector) c en ok reads

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr
