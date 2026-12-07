module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies

open CatSource (rel sb loc notT gated union compose)
open ExactRf (Tree eq andT)

abbrev sbOther := rel "sb_neq_loc!171"
abbrev scb := rel "scb!170"

def sbOtherTree (a b : V) : Tree :=
  eq (sbOther a.val b.val) (gated a.val b.val (andT [sb a.val b.val, notT (loc a.val b.val)]))

def scbTree (a b : V) : Tree :=
  let x := a.val
  let y := b.val
  eq (scb x y) (gated x y (union (sb x y) (union
    (compose sbOther (compose CatSource.hb sbOther) x y)
    (union (andT [CatSource.hb x y,loc x y]) (union (CatSource.mo x y) (CatSource.fr x y))))))

def tree (key : String) (a b : V) : Tree := if key == "scb" then scbTree a b else sbOtherTree a b

def families := ["scb", "sb_neq_loc"]

def roots (c : CatSource.Capture) := c.entries.filter (fun r => families.contains r.key)

def grid := families.flatMap fun k => (List.range Branch.Rows).flatMap fun i =>
  (List.range Branch.Rows).map fun j => (k,i,j)

/-- Complete candidate/complement grids for the two originally installed
families. No model values or root statuses are used by this checker. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  ((roots c).map CatSource.Entry.ends).isPerm grid && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      return r.slots.isSome && ExactRf.matchesTree c.rf.ast 56 r.term (tree r.key a b)) : Option Bool) == some true

/-- Satisfaction of the installed `sb_neq_loc` definitions only. `scb` is
captured and structurally checked here, but its equations are not discharged. -/
def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, r.key = "sb_neq_loc" →
    ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies
