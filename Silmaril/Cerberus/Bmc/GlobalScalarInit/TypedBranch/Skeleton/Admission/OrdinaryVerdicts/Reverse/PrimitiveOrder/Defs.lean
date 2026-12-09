module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder

/-- Raw source matrix operand, without an activity filter at either endpoint. -/
def cell (x : Extension) (key : String) (a b : V) : Bool :=
  if key == "po" then x.po a b else x.asw a b

def atom (key : String) (a b : V) : ExactRf.Tree :=
  if key == "po" then CatSource.po a.val b.val else CatSource.rel "asw!151" a.val b.val

def tree (key : String) (a b : V) (bit : Bool) : ExactRf.Tree :=
  ExactRf.eq (atom key a b) (CatSource.bool bit)

def rhs (c : CatSource.Capture) (r : CatSource.Entry) (a b : V) : Option Bool :=
  if ExactRf.matchesTree c.rf.ast 56 r.term (tree r.key a b true) then some true
  else if ExactRf.matchesTree c.rf.ast 56 r.term (tree r.key a b false) then some false else none

def families : List (String × Nat) := [("po",108),("asw",144)]

def roots (c : CatSource.Capture) := c.entries.filter (fun r => families.any (fun (k,_) => k == r.key))

def endpoints (key : String) := (List.range Branch.Rows).flatMap fun a =>
  (List.range Branch.Rows).map fun b => (key,a,b)

def operands (r : CatSource.Entry) : Option (V × V) := do
  return (← eventOf r.fromAid, ← eventOf r.toAid)

/-- The complete ordered PO and ASW grids and their queue windows. The
literal polarity is obtained from the exact equation, not a model readout. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && en.memory.start == 176 && 180 ≤ c.rf.ast.commonCount &&
  (families.all fun (key,first) =>
    let rs := (roots c).filter (·.key == key)
    (rs.map CatSource.Entry.ends).isPerm (endpoints key) &&
      (rs.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' first (Branch.Rows * Branch.Rows))) &&
  (roots c).all fun r => ((operands r).bind fun (a,b) => rhs c r a b).isSome

/-- Compare every installed literal to the independent raw source relation,
including the complement and every inactive endpoint. -/
def checkSource (c : CatSource.Capture) (x : Extension) : Bool :=
  (roots c).all fun r => ((do
    let (a,b) ← operands r
    return rhs c r a b == some (cell x r.key a b)) : Option Bool) == some true

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

/-- Both the installed queue attachment and evaluation of its indexed equations. -/
structure Attached (s : ClockJoint.Slice) (x : Extension) : Prop where
  indexed : PrimitiveOrder.indexed s.cat s.queue = true
  holds : Holds s.cat x

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder
