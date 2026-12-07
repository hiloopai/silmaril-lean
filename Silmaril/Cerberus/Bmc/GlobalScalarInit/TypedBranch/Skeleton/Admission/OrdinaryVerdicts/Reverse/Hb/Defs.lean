module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs
public import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb

open Cat

def step {n : Nat} (η : Env n) : Matrix n := fun a b =>
  RC11.matrix η "sb" a b || RC11.matrix η "sw" a b

def initialEdge {n : Nat} (η : Env n) (a b : Fin n) : Bool :=
  η.set .i a && η.baseSet .m b && !η.set .i b

/-- The no-release-head cut is why the pinned `sw_prime` literal false
can be proved without the installed release-sequence definitions. The
source initial edge injection must also match the exact installed cut. -/
def checkInputs {n : Nat} (η : Env n) (e : V ≃ Fin n) : Bool :=
  (vertices n).all (fun a => !(η.set .rel a || η.set .acqRel a || η.set .sc a)) &&
  (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b =>
    initialEdge η (e a) (e b) == (a.val == 0 && b.val != 0)

/-- Rank the actual guarded `sb | sw` steps, not `sb | rf` or any readout. -/
def checkRank {n : Nat} (η : Env n) (e : V ≃ Fin n) : Bool :=
  (step η).checkStrictRank η.active e.symm

def families := CatSource.HbRows.gridFamilies.map Prod.fst

def roots (c : CatSource.Capture) := c.entries.filter (fun r => families.contains r.key)

def tree (c : CatSource.Capture) (key : String) (a b : V) : Option ExactRf.Tree :=
  if key == "hb" then CatSource.template c.rf.ast "hb" a.val b.val
  else CatSource.HbRows.stepTemplate key a.val b.val

/-- Attach all four grids; check the recursive and step operand identities. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  CatSource.HbRows.checkGrid c && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let t ← tree c r.key a b
      return ExactRf.matchesTree c.rf.ast 56 r.term t) : Option Bool) == some true

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb
