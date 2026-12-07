module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow.Defs

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow

open ExactRf.Semantics (evalWith)

private theorem collectHolds (s : ClockJoint.Slice) (entries : List CatSource.Entry)
    (x : Extension) (h : ∀ e ∈ entries, evalWith (algebra x) s.cat.rf.ast 56 e.term = some (.bool true))
    (r : Root) (hr : r ∈ collect s entries) : evalWith (algebra x) r.ast 56 r.term = some (.bool true) := by
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp hr
  cases hslots : e.slots with
  | none => simp [hslots] at eq
  | some slots =>
    simp only [hslots, Option.map_some, Option.some.injEq] at eq
    subst r
    exact h e he

theorem holdsOfSlices (tid race release : ClockJoint.Slice) (x : Extension)
    (ht : CommonTid.Attached tid x) (hr : Race.Holds race x) (hl : ReleaseSequence.Holds release x) :
    Holds tid race release x := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact collectHolds tid _ x ht.holds r h
    · exact collectHolds race _ x hr r h
  · exact collectHolds release _ x hl r h

theorem jointOfBuild {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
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
  ⟨List.isPerm_iff.mp inventory, holdsOfSlices tid race release _
    (CommonTid.holds_of_build built clock tid tidIndex tidSource)
    (Race.holds_of_build built (Bool.and_eq_true_iff.mp partition).2 memory input clock race raceIndex).2
    (ReleaseSequence.holds_of_build built selector cut clock release relIndex)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow
