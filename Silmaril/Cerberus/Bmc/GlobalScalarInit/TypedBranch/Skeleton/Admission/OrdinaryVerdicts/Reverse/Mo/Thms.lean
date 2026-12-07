module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo

/-- Source CO ordering suffices for the indexed MO roots. This does not
check any Common clock assertions or assume truth of any installed MO root. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : Fin n → Int) (order : checkOrdering η clock = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (ok : indexed c en = true)
    (reads : Fr.checkReads c x = true) : Holds c (withClocks x (clock ∘ e)) :=
  moRoots built clock order c en ok reads

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo
