module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies

def families := ["hbf", "fhb"]

def roots (c : CatSource.Capture) := c.entries.filter (fun r => families.contains r.key)

def grid := families.flatMap fun k => (List.range Branch.Rows).flatMap fun a =>
  (List.range Branch.Rows).map fun b => (k,a,b)

/-- The pinned installed definitions use a literal false RHS, not an
unassigned model value or a tree simplified by the Lean evaluator. -/
def tree (key : String) (a b : V) : ExactRf.Tree :=
  let symbol := if key == "hbf" then "hbf!172" else "fhb!173"
  ExactRf.eq (CatSource.rel symbol a.val b.val) (CatSource.bool false)

def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  ((roots c).map CatSource.Entry.ends).isPerm grid && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      return r.slots.isSome && ExactRf.matchesTree c.rf.ast 56 r.term (tree r.key a b)) : Option Bool) == some true

/-- Satisfaction of just the indexed fence-helper roots. -/
def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies
