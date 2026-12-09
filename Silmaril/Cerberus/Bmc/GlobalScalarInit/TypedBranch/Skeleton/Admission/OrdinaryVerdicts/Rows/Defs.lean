module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

open ExactRf (Tree andT eq orT)
open CatSource (act compose rel clock bool gated union notT implies lt)

structure Row where
  key : String
  source : Nat
  target : Nat
  generic : Nat
  absolute : Nat
  ordinal : Nat
  rootTerm : Nat
  truth : Bool
  firstBit : Bool
  secondBit : Option Bool
  leftClock : Option Int
  rightClock : Option Int

def Row.ends (r : Row) := (r.key,r.source,r.target)

def diagonals := ["coh", "atomic1", "atomic2"]
def equations := ["psc", "psc_base", "psc_f"]
def orders := ["sc", "sb_rf"]
def families := diagonals ++ equations ++ orders

def extra (key : String) (a b : Nat) : Bool :=
  (equations ++ ["atomic1","atomic2","sc"]).contains key ||
  key == "sb_rf" && !CatSource.forwardClockPairs.contains (a,b)

def catView (c : CatSource.Capture) : CatSource.Capture :=
  {c with entries := c.entries.filter fun r => !extra r.key r.fromAid r.toAid}

def enumeratorView (c : Enumerator.Capture) : Enumerator.Capture :=
  let cat := c.memory.cat.filter fun r => !extra r.key r.fromAid r.toAid
  {c with memory := {c.memory with cat}}

structure Readouts where
  functionKey : Nat
  iteration : Nat
  rows : List Row

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def clockOf : List String → Option (Option Int × List String)
  | "unassigned"::rest => some (none,rest)
  | "(-"::x::rest => do
    let z ← (x.dropEnd 1).toString.toNat?
    if !x.endsWith ")" then none else some (some (-(Int.ofNat z)),rest)
  | x::rest => do return (some (Int.ofNat (← x.toNat?)),rest)
  | [] => none

def rowOf : List String → Option Row
  | k::a::b::g::q::i::term::root::bit::rest => do
    let (second,l,r) ←
      if orders.contains k then do
        let (l,tail) ← clockOf rest
        let (r,[]) ← clockOf tail | none
        some (none,l,r)
      else if equations.contains k then (do
        let [rhs] := rest | none
        return (some (← boolean rhs),none,none))
      else if diagonals.contains k && rest.isEmpty then some (none,none,none) else none
    return ⟨k,← a.toNat?,← b.toNat?,← g.toNat?,← q.toNat?,← i.toNat?,← term.toNat?,
      ← boolean root,← boolean bit,second,l,r⟩
  | _ => none

def decode (input : String) : Option Readouts := do
  if input.utf8ByteSize > 16*1024 then none else
  let (["function",fn,"iteration",it]::rest) :=
    (input.splitOn "\n").filter (· != "") |>.map (·.splitOn " ") | none
  return ⟨← fn.toNat?,← it.toNat?,← rest.mapM rowOf⟩

def Readouts.find (v : Readouts) (k : String) (a b : Nat) :=
  v.rows.find? (fun r => r.ends == (k,a,b))

def ref (c : CatSource.Capture) (k : String) (a b : Nat) : Tree :=
  .ref .bool ((CatSource.EcoRows.lhs c k a b).getD c.rf.ast.terms.size)

def psc := rel "psc!167"
def base := rel "psc_base!169"
def pscF := rel "psc_f!168"

def template (c : CatSource.Capture) (key : String) (a b : Nat) : Option Tree :=
  let r := ref c
  match key with
  | "atomic1" => some (notT (andT [act a, r "eco" a a]))
  | "atomic2" => some (notT (andT [act a, compose (r "fr") (r "mo") a a]))
  | "coh" => some (notT (andT [act a, compose (r "hb") (r "eco") a a]))
  | "sb_rf" => some (implies (andT [act a,act b,union (r "sb" a b) (r "rf-map" a b)])
      (lt (clock "sb_rf!184" a) (clock "sb_rf!184" b)))
  | "sc" => some (implies (andT [act a,act b,r "psc" a b]) (lt (clock "sc!185" a) (clock "sc!185" b)))
  | "psc" => some (eq (psc a b) (gated a b (union (r "psc_base" a b) (r "psc_f" a b))))
  | "psc_f" => some (eq (pscF a b) (bool false))
  | "psc_base" => some (eq (base a b) (gated a b (compose
      (fun i j => union (bool false) (rel "fhb!173" i j))
      (compose (rel "scb!170") (fun i j => union (bool false) (rel "hbf!172" i j))) a b)))
  | _ => none

def rowOk (c : CatSource.Capture) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (r : Row) : Bool :=
  ((do
    let entry ← c.find r.key r.source r.target
    let slot ← en.memory.cat.find? (fun x => (x.key,x.fromAid,x.toAid) == r.ends)
    let tree ← template c r.key r.source r.target
    return entry.term == r.rootTerm && entry.slots == some (r.generic,r.absolute) && (slot.generic,slot.withinMemory,slot.ordinal) ==
      (r.generic,r.absolute,r.ordinal) && it.beforeBlock[r.ordinal]? == some slot.root &&
      ExactRf.matchesTree c.rf.ast 56 entry.term tree) : Option Bool) == some true

/-- The sidecar is linked to the full installed CAT index, not the restricted
view used to reuse older readers. A missing operand reference cannot match. -/
def checkRows (c : CatSource.Capture) (en : Enumerator.Capture) (it : Enumerator.Iteration) (v : Readouts) : Bool :=
  let ids := List.range Branch.Rows
  let diag := diagonals.flatMap fun k => ids.map fun a => (k,a,a)
  let grid := (equations ++ orders).flatMap fun k => ids.flatMap fun a => ids.map fun b => (k,a,b)
  let expected := diag ++ grid
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  c.rf.ast.functionKey == v.functionKey && en.iterations[v.iteration]? == some it && it.ordinal == v.iteration &&
  ((c.entries.filter (fun r => families.contains r.key)).map CatSource.Entry.ends).isPerm expected &&
  (v.rows.map Row.ends).isPerm expected && v.rows.all (rowOk c en it)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts
