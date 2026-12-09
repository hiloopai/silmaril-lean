module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo

open ExactRf (Tree eq app)
open CatSource (coClk loc ev notT implies)

def writes : List Nat := [4,3,1,0]

def layout : List (String × Nat × Nat × Nat) :=
  (((writes.flatMap fun a => writes.map fun b => (a,b)).zipIdx).map fun ((a,b),i) => ("apart",a,b,182+i)) ++
  (List.range Branch.Rows).map fun a => ("clock",a,a,198+a)

def roots (c : CatSource.Capture) := c.entries.filter (fun r => r.key == "clock" || r.key == "apart")

def signTree (a : V) (zero : Tree) : Tree :=
  if a.val == 0 then eq (coClk a.val) zero else app .bool "gt" ">" [coClk a.val,zero]

def apartTree (a b : V) : Tree :=
  implies (ExactRf.andT [CatSource.act a.val, CatSource.act b.val, notT (eq (ev a.val) (ev b.val)), loc a.val b.val])
    (notT (eq (coClk a.val) (coClk b.val)))

def tree (c : CatSource.Capture) (key : String) (a b : V) : Option Tree :=
  if key == "clock" then (CatSource.zeroRef c.rf.ast).map (signTree a) else some (apartTree a b)

/-- The contiguous Common clock window, with the ordered writer square and
all six unconditional clock signs, in the pre-block memory queue. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && en.memory.start == 176 && 204 ≤ c.rf.ast.commonCount &&
  ((roots c).filterMap fun r => r.slots.map (fun (g,_) => (r.key,r.fromAid,r.toAid,g))).isPerm layout &&
  (roots c).length == layout.length && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let t ← tree c r.key a b
      return (r.key == "clock" || (writes.contains a.val && writes.contains b.val)) &&
        ExactRf.matchesTree c.rf.ast 56 r.term t) : Option Bool) == some true

def guardApart (x : Extension) (a b : V) : Bool := x.active a && x.active b && decide (a ≠ b) && x.loc a b

def sign (clock : V → Int) (a : V) : Bool :=
  if a.val == 0 then decide (clock a = 0) else decide (0 < clock a)

/-- Source-side clock checks. The pair guard is the installed one on the
writer square; no disequality is required at inactive endpoints. -/
def checkClocks (x : Extension) (clock : V → Int) : Bool :=
  let vs := Cat.vertices Branch.Rows
  vs.all (sign clock) && vs.all fun a => vs.all fun b =>
    !(writes.contains a.val && writes.contains b.val && guardApart x a b) || decide (clock a ≠ clock b)

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo
