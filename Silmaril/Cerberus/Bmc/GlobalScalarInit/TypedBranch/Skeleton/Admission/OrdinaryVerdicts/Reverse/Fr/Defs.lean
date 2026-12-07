module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Complete.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr

open ExactRf (eq andT)
open CatSource (fr ev bool rfMap mo compose notT gated)

def liveTree (a b : V) : ExactRf.Tree :=
  eq (fr a.val b.val) (gated a.val b.val
    (andT [compose (fun i j => rfMap j i) mo a.val b.val,notT (eq (ev a.val) (ev b.val))]))

def tree (read : Bool) (a b : V) : ExactRf.Tree :=
  if read then liveTree a b else eq (fr a.val b.val) (bool false)

def readAt (c : CatSource.Capture) (a : V) : Option Bool :=
  (c.rf.ast.rows.find? (·.aid == a.val)).map (·.read)

def roots (c : CatSource.Capture) := c.entries.filter (fun r => r.key == "fr")

def grid := (List.range Branch.Rows).flatMap fun a => (List.range Branch.Rows).map fun b => (a,b)

/-- The queue join, complete grid, typed trees and RF/MO operand identities.
The partition here comes from static Event metadata, not the model. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  ((roots c).map (fun r => (r.fromAid,r.toAid))).isPerm grid && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let read ← readAt c a
      return r.slots.isSome && ExactRf.matchesTree c.rf.ast 56 r.term (tree read a b) &&
        CatSource.EcoRows.frWired c r) : Option Bool) == some true

/-- Match captured static read classification against the source interpretation. -/
def checkReads (c : CatSource.Capture) (x : Extension) : Bool :=
  (Cat.vertices Branch.Rows).all fun a => readAt c a == some (x.read a)

/-- Only the defining FR roots, not the defining equations of their MO operands. -/
def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr
