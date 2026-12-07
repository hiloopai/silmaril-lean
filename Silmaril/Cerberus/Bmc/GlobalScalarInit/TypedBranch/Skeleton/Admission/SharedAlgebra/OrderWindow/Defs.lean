module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow

open OrdinaryVerdicts OrdinaryVerdicts.Reverse

structure Slices where
  clock : ClockJoint.Slices
  primitive : ClockJoint.Slice
  exportHb : ClockJoint.Slice
  eco : ClockJoint.Slice

/-- Choose one receipt per family. In particular take CAT HB, FR and MO
from the verdict receipt, not again from the export or ECO receipts. -/
def families (s : Slices) : List (ClockJoint.Slice × List CatSource.Entry) :=
  let v := s.clock.verdict
  [(v, Reverse.roots v.cat), (v, Hb.roots v.cat), (v, Fr.roots v.cat), (v, Mo.roots v.cat),
   (s.clock.psc, PscDependencies.roots s.clock.psc.cat),
   (s.clock.fence, PscFenceDependencies.roots s.clock.fence.cat),
   (s.clock.common, CommonCo.roots s.clock.common.cat),
   (s.primitive, PrimitiveOrder.roots s.primitive.cat),
   (s.exportHb, HbExport.roots s.exportHb.cat), (s.eco, Eco.roots s.eco.cat)]

def roots (s : Slices) : List JointWindow.Root :=
  (families s).flatMap fun (receipt, entries) => JointWindow.collect receipt entries

/-- The 724 newly joined positions, exclusive of the earlier 219. -/
def ordinals : List Nat :=
  List.range' 286 72 ++ List.range' 360 22 ++ List.range' 502 90 ++ List.range' 664 468 ++ List.range' 1240 72

def indexed (s : Slices) : Bool := ((roots s).map JointWindow.Root.ordinal).isPerm ordinals

def Holds (s : Slices) (a : Algebra) : Prop :=
  ∀ r ∈ roots s, ExactRf.Semantics.evalWith a r.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow
