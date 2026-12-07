module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies

/-- The source-built interpretation satisfies all indexed `sb_neq_loc` roots. -/
theorem sb_other_loc_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (en : Enumerator.Capture)
    (ok : indexed c en = true) : HoldsFamily c x "sb_neq_loc" :=
  sbOtherRoots built c en ok

/-- The source-built interpretation also satisfies the indexed `scb` roots. -/
theorem scb_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (c : CatSource.Capture) (en : Enumerator.Capture)
    (ok : indexed c en = true) : HoldsFamily c x "scb" :=
  scbRoots built c en ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies
