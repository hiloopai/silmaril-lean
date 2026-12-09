module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete
import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb

/-- The source interpretation satisfies `sb`, `sw_prime`, `sw`, and the guarded
CAT `hb` recurrence on the checked no-release-head cut. Not the HB export,
installed primitive definitions, or release-sequence equations. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (inputs : checkInputs η e = true)
    (c : CatSource.Capture) (en : Enumerator.Capture) (ok : indexed c en = true) : Holds c x :=
  hbRoots built inputs c en ok

/-- The separate rank certificate applies to the source's actual guarded `sb | sw`
steps. Recurrence existence uses positive closure and does not assume this rank. -/
theorem rank_of_check {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} (ok : checkRank η e = true) :
    ∀ a b, ((step η).guard η.active).Holds a b → e.symm a < e.symm b :=
  (Cat.Matrix.checkStrictRank_iff _ _ _).mp ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb
