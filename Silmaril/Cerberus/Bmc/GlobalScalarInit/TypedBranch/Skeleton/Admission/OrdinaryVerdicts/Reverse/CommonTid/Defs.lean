module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid

open ExactRf (eq)
open ExactRf.Semantics (evalWith)

def roots (c : CatSource.Capture) := c.entries.filter (·.key == "tid")

/-- The whole unconditional Common TID window, including inactive Events.
Enumerator agreement carries each receipt's own memory and solver indices. -/
def indexed (s : ClockJoint.Slice) : Bool :=
  let c := s.cat
  let rs := roots c
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check s.queue && Enumerator.agreesCat s.queue c &&
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && s.queue.memory.start == 176 &&
  c.rf.ast.commonCount ≥ 216 && rs.all (fun r => r.fromAid == r.toAid) &&
  (rs.map (·.fromAid)).isPerm (List.range Branch.Rows) &&
  (rs.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' 210 6)

def tree (a : V) (i : Nat) := eq (Race.tid a.val) (.ref .int i)

def rhs (c : CatSource.Capture) (r : CatSource.Entry) : Option Nat := do
  let (_, [_,i]) ← c.rf.ast.app r.term | none
  return i

def literalAt (c : MemoryAssertions.Capture) (i : Nat) : Option Int :=
  match c.terms[i]? with
  | some (.int z) => some z
  | _ => none

/-- Compare an integer AST literal, not an evaluated expression or model
readout, against the source-built label. The typed template pins the Event. -/
def checkSource (s : ClockJoint.Slice) (x : Extension) : Bool := (roots s.cat).all fun r =>
  ((do
    let a ← eventOf r.fromAid
    let i ← rhs s.cat r
    let z ← literalAt s.cat.rf.ast i
    return (z == x.threadLabel a) && ExactRf.matchesTree s.cat.rf.ast 56 r.term (tree a i)) : Option Bool) == some true

/-- On the pinned reader, `e` takes Event 0 to the only initial source
vertex. Independently check that the resulting two classes recover raw
externality on every source pair, not just live pairs. -/
def checkPartition {n : Nat} (η : Cat.Env n) (e : V ≃ Fin n) : Bool :=
  (Cat.vertices Branch.Rows).all (fun a => η.set .i (e a) == (a.val == 0)) && Race.checkThreads η

def Holds (s : ClockJoint.Slice) (x : Extension) : Prop :=
  ∀ r ∈ roots s.cat, evalWith (algebra x) s.cat.rf.ast 56 r.term = some (.bool true)

/-- Queue attachment and satisfaction for the selected numeric TID roots. -/
structure Attached (s : ClockJoint.Slice) (x : Extension) : Prop where
  indexed : CommonTid.indexed s = true
  holds : Holds s x

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid
