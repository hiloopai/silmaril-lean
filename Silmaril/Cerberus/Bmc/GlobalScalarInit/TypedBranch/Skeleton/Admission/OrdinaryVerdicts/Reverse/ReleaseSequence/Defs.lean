module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence

open CatSource (rel rfMap compose gated ev)
open ExactRf (eq Tree orT)

def rfstar := rel "rfstar!182"
def rsPrime := rel "rs_prime!181"
def rs := rel "rs!180"

def starBody (a b : Nat) := orT [rfMap a b, eq (ev a) (ev b), compose rfMap rfstar a b]

def template (key : String) (a b : V) : Option Tree :=
  match key with
  | "rfstar" => some (eq (rfstar a.val b.val) (gated a.val b.val (starBody a.val b.val)))
  | "rs_prime" => some (eq (rsPrime a.val b.val) (CatSource.bool false))
  | "rs" => some (eq (rs a.val b.val) (gated a.val b.val (compose rsPrime rfstar a.val b.val)))
  | _ => none

def families : List (String × Nat) := [("rs",954),("rs_prime",990),("rfstar",1026)]

def roots (c : CatSource.Capture) := c.entries.filter fun r => families.any (fun f => f.1 == r.key)

def windows (c : CatSource.Capture) : Bool := families.all fun (key,start) =>
  let rows := c.entries.filter (·.key == key)
  ((rows.map fun r => (r.fromAid,r.toAid)).isPerm Eco.grid) &&
  (rows.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' start 36)

def wired (c : CatSource.Capture) (r : CatSource.Entry) : Bool :=
  match r.key with
  | "rfstar" => CatSource.EcoRows.rfStarWired c r
  | "rs" => CatSource.EcoRows.rsWired c r
  | "rs_prime" => true
  | _ => false

def indexed (s : ClockJoint.Slice) : Bool :=
  let c := s.cat
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check s.queue && Enumerator.agreesCat s.queue c &&
  c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && s.queue.memory.start == 176 &&
  windows c && Eco.rfInventory c && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let t ← template r.key a b
      return ExactRf.matchesTree c.rf.ast 56 r.term t && wired c r) : Option Bool) == some true

/-- For the bounded false `rs_prime` grid the prepared tail `W & ~NA`
contains no active source event. No test of captured root truth is involved. -/
def checkTail {n : Nat} (η : Cat.Env n) : Bool :=
  (Cat.vertices n).all fun b => !(η.active b && η.set .w b && !η.set .na b)

def Holds (s : ClockJoint.Slice) (x : Extension) : Prop :=
  ∀ r ∈ roots s.cat, ExactRf.Semantics.evalWith (algebra x) s.cat.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence
