module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Check.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction

open _root_.Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected (Edge Execution Relation)
open GuardBinding.Semantics.Decision (wireName)

def active (x : Extension) : List V := (Cat.vertices Branch.Rows).filter x.active

def grid (x : Extension) : List Edge := (active x).flatMap fun a => (active x).map fun b => (a.val,b.val)

def ordinary {n : Nat} (η : Cat.Env n) (e : V ≃ Fin n) (x : Extension) : List Nat :=
  ((active x).filter fun a => !η.set .i (e a)).map Fin.val

/-- Positive cells only, then drop pairs with either endpoint outside the ordinary domain. -/
def select (ids : List Nat) (cells : List (Edge × Bool)) : List Edge :=
  Projected.restrict ids (cells.filterMap fun (p, bit) => if bit then some p else none)

def bit (s : ClockJoint.Slice) (x : Extension) (p : Edge) : Option Bool := do
  let .bool b ← ExactRf.Semantics.evalTreeWith (algebra x) s.cat.rf.ast 56 (race p.1 p.2) | none
  return b

def sourceReport {n : Nat} (η : Cat.Env n) (e : V ≃ Fin n) (s : ClockJoint.Slice)
    (x : Extension) : Option (List Edge) := do
  let cells ← (grid x).mapM fun p => (p, ·) <$> bit s x p
  return select (ordinary η e x) cells

def cellCheck (p : Execution) (s : ClockJoint.Slice) (x : Extension) (c : Projected.Cell) : Bool :=
  ExactRf.matchesTree p.ast 56 c.term (race c.source c.target) &&
  ((do
    let lhs ← CatSource.EcoRows.lhs s.cat "race" c.source c.target
    return Projected.Wire.termsSame p.ast s.cat.rf.ast 64 c.term lhs) : Option Bool) == some true &&
  ExactRf.Semantics.evalWith (algebra x) p.ast 56 c.term == some (.bool c.bit) &&
  bit s x c.ends == some c.bit

def ubFamily (p : Execution) : List String :=
  (p.relations.filter (·.role == "ub")).map Relation.name

def check (p : Execution) (s : ClockJoint.Slice) (x : Extension) (r : Relation) {n : Nat}
    (η : Cat.Env n) (e : V ≃ Fin n) : Bool :=
  p.iteration == 0 && Projected.agreesSource p s.cat &&
  s.queue.iterations.head?.any (Projected.agreesIteration p s.queue) &&
  (Projected.activeIds p).isPerm ((active x).map Fin.val) &&
  (Projected.ordinaryIds p).isPerm (ordinary η e x) &&
  ubFamily p == [wireName "race"] &&
  (r.cells.map Projected.Cell.ends).isPerm (grid x) && r.cells.all (cellCheck p s x) &&
  ((do
    let source ← sourceReport η e s x
    let returned ← r.returned
    return returned.isPerm source && p.raceFree == source.isEmpty) : Option Bool) == some true

/-- Agreement of the only UB family returned in this projection, not an SMT verdict. -/
def Agrees (p : Execution) (s : ClockJoint.Slice) (x : Extension) (r : Relation) {n : Nat}
    (η : Cat.Env n) (e : V ≃ Fin n) : Prop :=
  p.iteration = 0 ∧ Projected.agreesSource p s.cat = true ∧
  s.queue.iterations.head?.any (Projected.agreesIteration p s.queue) = true ∧
  (Projected.activeIds p).isPerm ((active x).map Fin.val) = true ∧
  ubFamily p = [wireName "race"] ∧
  p.relation "ub" (wireName "race") = some r ∧
  (Projected.ordinaryIds p).isPerm (ordinary η e x) = true ∧
  (r.cells.map Projected.Cell.ends).isPerm (grid x) = true ∧
  (∀ c ∈ r.cells, cellCheck p s x c = true) ∧
  ∃ source returned, sourceReport η e s x = some source ∧ r.returned = some returned ∧
    returned.isPerm source = true ∧ p.raceFree = source.isEmpty

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction
