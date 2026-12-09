module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow

/-- An installed ordinal paired with a reference in its own receipt's AST. -/
structure Root where
  ordinal : Nat
  ast : MemoryAssertions.Capture
  term : Nat

def collect (s : ClockJoint.Slice) (entries : List CatSource.Entry) : List Root :=
  entries.filterMap fun r => r.slots.map fun (_, localSlot) =>
    ⟨s.queue.memory.start + localSlot, s.cat.rf.ast, r.term⟩

def roots (tid race release : ClockJoint.Slice) : List Root :=
  collect tid (CommonTid.roots tid.cat) ++ collect race (Race.roots race.cat) ++
    collect release (ReleaseSequence.roots release.cat)

/-- Six TID, 72 race/conflict and 108 release-sequence definitions. This is
an inventory of the selected pre-block roots, not of the full query. -/
def ordinals : List Nat := List.range' 388 6 ++ List.range' 592 72 ++ List.range' 1132 108

def indexed (tid race release : ClockJoint.Slice) : Bool :=
  ((roots tid race release).map Root.ordinal).isPerm ordinals

def Holds (tid race release : ClockJoint.Slice) (x : Extension) : Prop :=
  ∀ r ∈ roots tid race release,
    ExactRf.Semantics.evalWith (algebra x) r.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow
