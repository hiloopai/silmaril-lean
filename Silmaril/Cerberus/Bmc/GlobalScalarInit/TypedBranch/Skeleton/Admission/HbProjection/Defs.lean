module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows.Defs
public import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection

open Cat (Matrix vertices)
open GuardBinding.Semantics.Decision (wireName)

private def families := ["hb", "sb", "sw", "sw_prime"]

structure Row where
  key : String
  source : Nat
  target : Nat
  generic : Nat
  absolute : Nat
  ordinal : Nat
  bit : Bool
  root : Bool

def Row.ends (r : Row) := (r.key, r.source, r.target)

structure Readouts where
  functionKey : Nat
  iteration : Nat
  guards : List (Nat × Bool)
  rows : List Row

private def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

private def guardOf : List String → Option (Nat × Bool)
  | ["guard",i,g] => do return (← i.toNat?, ← boolean g)
  | _ => none

private def rowOf : List String → Option Row
  | [key,a,b,g,q,i,bit,root] => do
    return ⟨key, ← a.toNat?, ← b.toNat?, ← g.toNat?, ← q.toNat?, ← i.toNat?, ← boolean bit, ← boolean root⟩
  | _ => none

/-- The readout format contains only typed, pre-completion Boolean values.
An unknown or non-Boolean result is rejected, not interpreted as false. -/
def decode (input : String) : Option Readouts := do
  if input.utf8ByteSize > 16 * 1024 then none else
  let (header :: cells) := (input.splitOn "\n").filter (· != "") |>.map (·.splitOn " ") | none
  let ["function",fn,"iteration",it] := header | none
  if cells.length < 6 then none else
    return ⟨← fn.toNat?, ← it.toNat?, ← (cells.take 6).mapM guardOf, ← (cells.drop 6).mapM rowOf⟩

def Readouts.active (r : Readouts) (i : Fin Branch.Rows) : Bool :=
  r.guards.lookup i.val |>.getD false

/-- Only used on the checked active cut. The inventory check forbids
missing cells there; cells off the active cut have no semantic role. -/
def Readouts.matrix (r : Readouts) (key : String) : Matrix Branch.Rows := fun i j =>
  ((r.rows.find? (fun c => c.ends == (key,i.val,j.val))).map Row.bit).getD false

def Readouts.hb (r : Readouts) := r.matrix "hb"
def Readouts.step (r : Readouts) : Matrix Branch.Rows := fun i j => r.matrix "sb" i j || r.matrix "sw" i j

@[expose] def Readouts.checkRecurrence (r : Readouts) : Bool :=
  (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b =>
    !(r.active a && r.active b) || r.hb a b == (r.step a b ||
      (vertices Branch.Rows).any fun k => r.active k && r.step a k && r.hb k b)

private def rowOk (c : CatSource.Capture) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (t : Table) (r : Row) : Bool :=
  ((do
    let entry ← c.find r.key r.source r.target
    let (_, [lhs,_]) ← c.rf.ast.app entry.term | none
    let slot ← en.memory.cat.find? (fun x => (x.key,x.fromAid,x.toAid) == r.ends)
    return r.root && entry.slots == some (r.generic,r.absolute) &&
      (slot.generic,slot.withinMemory,slot.ordinal) == (r.generic,r.absolute,r.ordinal) &&
      it.beforeBlock[r.ordinal]? == some slot.root &&
      strict t c.rf.ast lhs == some (.bool r.bit)) : Option Bool) == some true

private def installedRoot (c : CatSource.Capture) (en : Enumerator.Capture) (slice : Slice)
    (e : CatSource.Entry) : Bool :=
  (e.slots.any fun (g,q) =>
    (en.memory.cat.find? (fun x => (x.key,x.fromAid,x.toAid) == (e.key,e.fromAid,e.toAid))).any fun slot =>
      (slot.generic,slot.withinMemory) == (g,q) &&
      (atSlot slice slot.ordinal).any fun root =>
        root.role == "memory" && root.within == q && SameTerm slice c.rf.ast root.term e.term)

private def sourceCheck (c : CatSource.Capture) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (slice : Slice) (graph : Projected.Execution) (t : Table) (r : Readouts) : Bool :=
  let ids := (vertices Branch.Rows).filter r.active
  let expected := families.flatMap fun k => ids.flatMap fun a => ids.map fun b => (k,a.val,b.val)
  Enumerator.check en && Enumerator.agreesCat en c &&
  en.iterations[r.iteration]? == some it && r.iteration == it.ordinal && r.functionKey == en.ast.functionKey &&
  (r.guards.map Prod.fst).isPerm (List.range Branch.Rows) &&
  r.guards.all (fun (i,g) => t.get (wireName "guard!162") (eventVec i) == some (.bool g)) &&
  Projected.agreesSource graph c && Projected.agreesIteration graph en it &&
  (Projected.activeIds graph).isPerm (ids.map Fin.val) &&
  ["po","asw"].all (fun name => (graph.relation "core" (wireName name)).any (Projected.relationCheck graph)) &&
  (r.rows.map Row.ends).isPerm expected && r.rows.all (rowOk c en it t) &&
  c.entries.all (fun e => !families.contains e.key ||
    (installedRoot c en slice e && strict t c.rf.ast e.term == some (.bool true)))

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Check strict same-iteration reads against one successful admission table,
then check the active recurrence and rank. No model cells are synthesized. -/
def check (l : ExactRf.Linked s m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (slice : Slice) (inputs : Inputs) (t : Table)
    (r : Readouts) (rank : Fin Branch.Rows → Fin Branch.Rows) : Bool :=
  slice.iteration == r.iteration && (Admission.check slice en it inputs).any (· == t) &&
    CatSource.HbRows.check l c && sourceCheck c en it slice inputs.graph t r &&
    r.checkRecurrence && r.step.checkStrictRank r.active rank

theorem checkFacts (l : ExactRf.Linked s m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (slice : Slice) (inputs : Inputs) (t : Table)
    (r : Readouts) (rank : Fin Branch.Rows → Fin Branch.Rows)
    (ok : check l c en it slice inputs t r rank = true) :
    r.checkRecurrence = true ∧ r.step.checkStrictRank r.active rank = true := by
  simp only [check, Bool.and_eq_true] at ok
  exact ⟨ok.1.2, ok.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection
