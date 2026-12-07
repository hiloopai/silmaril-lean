module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CommonTid
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid

/-- The selected Common TID equations hold unconditionally in the source
interpretation, even for inactive Events. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (s : ClockJoint.Slice)
    (link : indexed s = true) (source : checkSource s x = true) : Attached s (Mo.withClocks x clock) :=
  attachedOfBuild built clock s link source

/-- The two validated receipts share the source partition, reindexing and
clock interpretation, not their term-table indices. This is not a verdict. -/
theorem joint_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (partition : checkPartition η e = true)
    (memory : Race.checkMemory η = true) (input : Hb.checkInputs η e = true)
    (clock : V → Int) (tid races : ClockJoint.Slice)
    (link : indexed tid = true) (source : checkSource tid x = true)
    (raceIndex : Race.indexed races (fun a => η.set .w (e a)) (fun a => η.set .a (e a)) = true) :
    Attached tid (Mo.withClocks x clock) ∧ Hb.Holds races.cat (Mo.withClocks x clock) ∧
      Race.Holds races (Mo.withClocks x clock) :=
  ⟨holds_of_build built clock tid link source,
    Race.holds_of_build built (Bool.and_eq_true_iff.mp partition).2 memory input clock races raceIndex⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid
