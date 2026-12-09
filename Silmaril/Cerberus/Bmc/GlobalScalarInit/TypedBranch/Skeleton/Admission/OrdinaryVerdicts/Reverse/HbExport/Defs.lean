module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport

open CatSource (hb hbExport gated)
open ExactRf (Tree eq)

def tree (a b : V) : Tree := eq (hbExport a.val b.val) (gated a.val b.val (hb a.val b.val))

def roots (c : CatSource.Capture) := c.entries.filter (·.key == "hb-export")

def grid := (List.range Branch.Rows).flatMap fun a => (List.range Branch.Rows).map fun b => (a,b)

/-- The HB reference is the actual left-hand application of the
corresponding CAT recurrence equation in this very term table. -/
def wired (c : CatSource.Capture) (r : CatSource.Entry) : Option Bool := do
  let (op,[_,rhs]) ← c.rf.ast.app r.term | none
  let (gate,[body,_,_]) ← c.rf.ast.app rhs | none
  return op.op == "eq" && gate.op == "and" &&
    some body == CatSource.EcoRows.lhs c "hb" r.fromAid r.toAid

def exportIndexed (s : ClockJoint.Slice) : Bool :=
  let c := s.cat
  let rs := roots c
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && s.queue.memory.start == 176 &&
  ((rs.map fun r => (r.fromAid,r.toAid)).isPerm grid) &&
  (rs.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' 1098 36) && rs.all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      return ExactRf.matchesTree c.rf.ast 56 r.term (tree a b) && wired c r == some true) : Option Bool) == some true

/-- Both the co-captured CAT recurrence slice and the complete distinct
builtin export grid, with guarded operands and original queue placement. -/
def indexed (s : ClockJoint.Slice) : Bool := Hb.indexed s.cat s.queue && exportIndexed s

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

/-- Both grids hold in the same interpretation and the same receipt,
without identifying AST indices with any other run. -/
structure Attached (s : ClockJoint.Slice) (x : Extension) : Prop where
  indexed : HbExport.indexed s = true
  hb : Hb.Holds s.cat x
  exported : Holds s.cat x

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport
