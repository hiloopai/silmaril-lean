module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race

open CatSource (rel hb gated loc clock bool notT union)
open ExactRf (Tree eq andT)

def conflict := rel "conflict!166"
def race := rel "race!165"
def tid := clock "tid!163"

def ext (a b : Nat) := notT (eq (tid a) (tid b))

def conflictBody (a b : Nat) (wA wB : Bool) := andT [union (bool wA) (bool wB), loc a b]

def raceBody (a b : Nat) (bothAtomic : Bool) :=
  andT [ext a b, andT [andT [andT [conflict a b, notT (hb a b)], notT (hb b a)], notT (bool bothAtomic)]]

def template (key : String) (a b : V) (writer atomic : V → Bool) : Option Tree :=
  match key with
  | "race" => some (eq (race a.val b.val) (gated a.val b.val (raceBody a.val b.val (atomic a && atomic b))))
  | "conflict" => some (eq (conflict a.val b.val) (gated a.val b.val (conflictBody a.val b.val (writer a) (writer b))))
  | _ => none

def families : List (String × Nat) := [("race",414),("conflict",450)]
def roots (c : CatSource.Capture) := c.entries.filter fun r => families.any fun f => f.1 == r.key

def windows (c : CatSource.Capture) : Bool := families.all fun (key,start) =>
  let rs := c.entries.filter (·.key == key)
  ((rs.map fun r => (r.fromAid,r.toAid)).isPerm HbExport.grid) &&
  (rs.filterMap fun r => r.slots.map Prod.fst).isPerm (List.range' start 36)

/-- The Boolean literals are checked against the source W and A classes.
Both defining grids and the co-captured CAT HB slice keep installed slots. -/
def indexed (s : ClockJoint.Slice) (writer atomic : V → Bool) : Bool :=
  let c := s.cat
  Hb.indexed c s.queue && c.rf.ast.functionKey == 484 && c.rf.ast.queuePrefix == 2 && s.queue.memory.start == 176 &&
  windows c && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let t ← template r.key a b writer atomic
      return ExactRf.matchesTree c.rf.ast 56 r.term t && (r.key != "race" || CatSource.EcoRows.raceWired c r)) : Option Bool) == some true

/-- This cut uses the initial/ordinary partition only when it induces the
same externality as the source thread relation on the whole raw grid. -/
def checkThreads {n : Nat} (η : Cat.Env n) : Bool :=
  (Cat.vertices n).all fun a => (Cat.vertices n).all fun b =>
    (threadLabel (η.set .i a) != threadLabel (η.set .i b)) == η.rel .ext a b

/-- The unconditionally present location operand is in the prepared
location domain `M × M` at every captured pair, even inactive pairs. -/
def checkMemory {n : Nat} (η : Cat.Env n) : Bool := (Cat.vertices n).all (η.baseSet .m)

def Holds (s : ClockJoint.Slice) (x : Extension) : Prop :=
  ∀ r ∈ roots s.cat, ExactRf.Semantics.evalWith (algebra x) s.cat.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race
