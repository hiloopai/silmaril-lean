module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.EcoRows

private def args (c : Capture) (op : String) (term : Nat) : Option (List Nat) := do
  let (d, xs) ← c.rf.ast.app term
  if d.op == op then some xs else none

def lhs (c : Capture) (key : String) (a b : Nat) : Option Nat := do
  let e ← c.find key a b
  if isMap key then some e.term else
  let [x, _] ← args c "eq" e.term | none
  some x

private def body (c : Capture) (e : Entry) : Option Nat := do
  let [_, rhs] ← args c "eq" e.term | none
  let [b, _, _] ← args c "and" rhs | none
  some b

private def composed (c : Capture) (term : Nat) (left right : Nat → Option Nat) : Bool :=
  (args c "or" term).any fun xs => xs.length == 6 && (List.range 6).all fun k => (do
    let [_, x, y] ← args c "and" (← xs[k]?) | none
    return x == (← left k) && y == (← right k)) == some true

private def complement (c : Capture) (e : Entry) : Bool :=
  let read i := (c.rf.ast.rows.find? (·.aid == i)).any (·.read)
  (e.key == "mo" && (read e.fromAid || read e.toAid)) || (e.key == "fr" && !read e.fromAid)

private def cellCheck (c : Capture) (e : Entry) : Bool :=
  if complement c e then
    e.slots.any (fun (g,q) => c.rf.ast.commonCount ≤ g && g < c.rf.ast.genericCount &&
      q == c.rf.ast.queuePrefix + g && q < c.rf.ast.queueCount) &&
    (ExactRf.matchesTree c.rf.ast 40 e.term
      (ExactRf.eq ((if e.key == "mo" then mo else fr) e.fromAid e.toAid) (bool false)))
  else checkEntry c e

private def wired (c : Capture) (e : Entry) : Option Bool := do
  let a := e.fromAid
  let b := e.toAid
  if complement c e then some true else
  match e.key with
  | "mo" => return (← body c e) == (← lhs c "co-map" a b)
  | "fr" =>
    let [comp, _] ← args c "and" (← body c e) | none
    return composed c comp (fun k => lhs c "rf-map" k a) (fun k => lhs c "mo" k b)
  | "eco" =>
    let [rf, tail1] ← args c "or" (← body c e) | none
    let [mo, tail2] ← args c "or" tail1 | none
    let [fr, tail3] ← args c "or" tail2 | none
    let [coRf, frRf] ← args c "or" tail3 | none
    return rf == (← lhs c "rf-map" a b) && mo == (← lhs c "mo" a b) && fr == (← lhs c "fr" a b) &&
      composed c coRf (lhs c "mo" a) (fun k => lhs c "rf-map" k b) &&
      composed c frRf (lhs c "fr" a) (fun k => lhs c "rf-map" k b)
  | _ => return isMap e.key

/-- For FR, check capture-local identity of the inverse-RF and MO operands.
The caller separately checks the typed root tree and the static read partition. -/
def frWired (c : Capture) (e : Entry) : Bool := e.key == "fr" && wired c e == some true

/-- Check local identity of the CO-map in a non-complement MO row. -/
def moWired (c : Capture) (e : Entry) : Bool := e.key == "mo" && wired c e == some true

/-- Check every direct operand and every composition operand against the
same-table RF map and the MO/FR defining left-hand applications. -/
def ecoWired (c : Capture) (e : Entry) : Bool := e.key == "eco" && wired c e == some true

/-- The star base and recursive pivots use the checked RF operand inventory
and this receipt's own `rfstar` defining left sides. -/
def rfStarWired (c : Capture) (e : Entry) : Bool := e.key == "rfstar" && ((do
  let [rf,_,step] ← args c "or" (← body c e) | none
  return some rf == lhs c "rf-map" e.fromAid e.toAid &&
    composed c step (lhs c "rf-map" e.fromAid) (fun k => lhs c "rfstar" k e.toAid)) : Option Bool) == some true

/-- Both operand grids of `rs_prime ; rfstar` are defining left sides in
this same term table. -/
def rsWired (c : Capture) (e : Entry) : Bool := e.key == "rs" && ((do
  return composed c (← body c e) (lhs c "rs_prime" e.fromAid) (fun k => lhs c "rfstar" k e.toAid)) :
  Option Bool) == some true

/-- Index the conflict and both oriented HB applications at the actual
nested operand positions of the race definition. -/
def raceWired (c : Capture) (r : Entry) : Bool := r.key == "race" && ((do
  let [_, diff] ← args c "and" (← body c r) | none
  let [diff, _] ← args c "and" diff | none
  let [diff, rev] ← args c "and" diff | none
  let [conf, fwd] ← args c "and" diff | none
  let [forward] ← args c "not" fwd | none
  let [backward] ← args c "not" rev | none
  return some conf == lhs c "conflict" r.fromAid r.toAid &&
    some forward == lhs c "hb" r.fromAid r.toAid && some backward == lhs c "hb" r.toAid r.fromAid) : Option Bool) == some true

private def cohWired (c : Capture) (a : Nat) : Option Bool := do
  let e ← c.find "coh" a a
  let [gate] ← args c "not" e.term | none
  let [_, comp] ← args c "and" gate | none
  return composed c comp (lhs c "hb" a) (fun k => lhs c "eco" k a)

def families := ["rf-map", "co-map", "mo", "fr", "eco"]

/-- Restrict extra `eco` inventory back to the structural `hb` capture's keys.
Keep the original term table, so no references are renumbered. -/
def hbView (c : Capture) : Capture :=
  {c with entries := c.entries.filter fun e =>
    let p := (e.fromAid,e.toAid)
    match e.key with
    | "rf-map" => rfPairs.contains p
    | "co-map" | "mo" => moPairs.contains p
    | "fr" => frPairs.contains p
    | "eco" => ecoPairs.contains p
    | _ => true}

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}

/-- Full typed `eco` cone of the pinned six-Event sample. Builtin maps are
operands, not installed roots. The row templates retain endpoint and pivot guards. -/
def check (l : ExactRf.Linked s m r) (c : Capture) : Bool :=
  let slots := c.entries.filterMap (fun e => e.slots.map Prod.fst)
  let grid := (List.range 6).flatMap fun a => (List.range 6).map fun b => (a,b)
  HbRows.check l (hbView c) && slots == slots.eraseDups &&
  families.all (fun name =>
    ((c.entries.filter (·.key == name)).map fun e => (e.fromAid,e.toAid)).isPerm grid &&
    grid.all fun (a,b) => (c.find name a b).any fun e => cellCheck c e && wired c e == some true) &&
  (List.range 6).all (fun a => cohWired c a == some true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.EcoRows
