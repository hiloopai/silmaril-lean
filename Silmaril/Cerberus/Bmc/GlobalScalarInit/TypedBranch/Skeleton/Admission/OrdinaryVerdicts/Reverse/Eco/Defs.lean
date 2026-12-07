module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco

open CatSource (rfMap mo fr compose union gated)

def body (a b : Nat) := union (rfMap a b) (union (mo a b) (union (fr a b)
  (union (compose mo rfMap a b) (compose fr rfMap a b))))

def tree (a b : V) := ExactRf.eq (CatSource.eco a.val b.val) (gated a.val b.val (body a.val b.val))

def roots (c : CatSource.Capture) := c.entries.filter (·.key == "eco")

def grid := (List.range Branch.Rows).flatMap fun a => (List.range Branch.Rows).map fun b => (a,b)

/-- RF is an operand inventory, not a set of installed assertion roots. -/
def rfInventory (c : CatSource.Capture) : Bool :=
  let rs := c.entries.filter (·.key == "rf-map")
  ((rs.map fun r => (r.fromAid,r.toAid)).isPerm grid) && rs.all fun r =>
    r.slots.isNone && ExactRf.matchesTree c.rf.ast 56 r.term (rfMap r.fromAid r.toAid)

/-- The complete ECO window and exact typed trees, with all direct and
pivot dependencies checked against their own entries in the same table. -/
def exportIndexed (c : CatSource.Capture) : Bool :=
  let rs := roots c
  ((rs.map fun r => (r.fromAid,r.toAid)).isPerm grid) &&
  (rs.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' 738 36) && rs.all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      return ExactRf.matchesTree c.rf.ast 56 r.term (tree a b) && CatSource.EcoRows.ecoWired c r) : Option Bool) == some true

def indexed (s : ClockJoint.Slice) : Bool :=
  let c := s.cat
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && s.queue.memory.start == 176 &&
  ((Fr.roots c).filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' 774 36) &&
  ((Mo.roots c).filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' 810 36) &&
  Fr.indexed c s.queue && Mo.indexed c s.queue && rfInventory c && exportIndexed c

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

/-- Same-receipt installed dependencies and ECO roots in one interpretation. -/
structure Attached (s : ClockJoint.Slice) (x : Extension) : Prop where
  indexed : Eco.indexed s = true
  mo : Mo.Holds s.cat x
  fr : Fr.Holds s.cat x
  eco : Holds s.cat x

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco
