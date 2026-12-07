module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.JointWindow

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow

set_option maxRecDepth 4096 in
theorem ordinals_nodup : ordinals.Nodup := by decide

/-- Collect ordinal/term pairs without changing the denotation of a root. -/
theorem collect_holds (s : ClockJoint.Slice) (entries : List CatSource.Entry) (x : Extension)
    (h : ∀ e ∈ entries, ExactRf.Semantics.evalWith (algebra x) s.cat.rf.ast 56 e.term = some (.bool true))
    (r : Root) (hr : r ∈ collect s entries) : ExactRf.Semantics.evalWith (algebra x) r.ast 56 r.term = some (.bool true) :=
  collectHolds s entries x h r hr

/-- Build the joint certificate from source checks and three independent
receipt attachments, without identifying any of their term-table indices. -/
theorem joint_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (tid race release : ClockJoint.Slice)
    (inventory : indexed tid race release = true)
    (partition : CommonTid.checkPartition η e = true) (memory : Race.checkMemory η = true)
    (input : Hb.checkInputs η e = true) (tidIndex : CommonTid.indexed tid = true)
    (tidSource : CommonTid.checkSource tid x = true)
    (raceIndex : Race.indexed race (fun a => η.set .w (e a)) (fun a => η.set .a (e a)) = true)
    (selector : checkSelector η inv = true) (cut : ReleaseSequence.checkTail η = true)
    (relIndex : ReleaseSequence.indexed release = true) :
    ((roots tid race release).map Root.ordinal).Perm ordinals ∧
      Holds tid race release (Mo.withClocks x clock) :=
  jointOfBuild built clock tid race release inventory partition memory input tidIndex tidSource raceIndex selector cut relIndex

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow
