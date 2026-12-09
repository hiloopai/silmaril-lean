module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows

open ExactRf (Tree eq)

private def args (c : Capture) (op : String) (term : Nat) : Option (List Nat) := do
  let (d, xs) ← c.rf.ast.app term
  if d.op == op then some xs else none

private def lhs (c : Capture) (key : String) (a b : Nat) : Option Nat := do
  let e ← c.find key a b
  let [x, _] ← args c "eq" e.term | none
  some x

private def stepWired (c : Capture) (term a b : Nat) : Option Bool := do
  let xs ← args c "or" term
  return xs == [← lhs c "sb" a b, ← lhs c "sw" a b]

private def hbWired (c : Capture) (e : Entry) : Option Bool := do
  let [_, rhs] ← args c "eq" e.term | none
  let [body, _, _] ← args c "and" rhs | none
  let [base, recursive] ← args c "or" body | none
  let pivots ← args c "or" recursive
  let initial ← stepWired c base e.fromAid e.toAid
  return initial && (List.range 6).all fun k => (do
    let [_, step, next] ← args c "and" (← pivots[k]?) | none
    return (← stepWired c step e.fromAid k) && next == (← lhs c "hb" k e.toAid)) == some true

private def cohWired (c : Capture) (a : Nat) : Option Bool := do
  let e ← c.find "coh" a a
  let [gate] ← args c "not" e.term | none
  let [_, body] ← args c "and" gate | none
  let pivots ← args c "or" body
  return (List.range 6).all fun k => (do
    let [_, h, _] ← args c "and" (← pivots[k]?) | none
    return h == (← lhs c "hb" a k)) == some true

@[expose] def stepTemplate (key : String) (a b : Nat) : Option Tree :=
  let prime := rel "sw_prime!179" a b
  match key with
  | "sb" => some (eq (sb a b) (gated a b (union (po a b) (bool (a == 0 && b != 0)))))
  | "sw" => some (eq (sw a b) (gated a b (union prime (rel "asw!151" a b))))
  | "sw_prime" => some (eq prime (bool false))
  | _ => none

private def primeWired (c : Capture) (e : Entry) : Option Bool := do
  let [_, rhs] ← args c "eq" e.term | none
  let [body, _, _] ← args c "and" rhs | none
  let [prime, _] ← args c "or" body | none
  return prime == (← lhs c "sw_prime" e.fromAid e.toAid)

private def rowOK (c : Capture) (key : String) (base a b : Nat) : Bool :=
  (c.find key a b).any fun e =>
    let slot := base + (35 - (6*a+b))
    e.slots == some (slot, c.rf.ast.queuePrefix + slot) &&
    (if key == "hb" then checkEntry c e && hbWired c e == some true
     else (stepTemplate key a b).any (ExactRf.matchesTree c.rf.ast 40 e.term) &&
       (key != "sw" || primeWired c e == some true))

def gridFamilies : List (String × Nat) := [("hb",846), ("sw",882), ("sw_prime",918), ("sb",1062)]

/-- Full typed step and recurrence inventory, independent of any readout. -/
def checkGrid (c : Capture) : Bool := gridFamilies.all fun (key,base) =>
  (c.entries.filter (·.key == key)).length == 36 &&
    (List.range 6).all fun a => (List.range 6).all (rowOK c key base a)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}

/-- Complete installed row coverage for the pinned six-Event `hb` slice.
Check the exact typed trees, queue slots and within-capture operand IDs.
No rank or model values are inputs to this structural check. -/
def check (l : ExactRf.Linked s m r) (c : Capture) : Bool :=
  let selected (e : Entry) := match e.key with
    | "hb" => hbPairs.contains (e.fromAid,e.toAid)
    | "sb" => seqPairs.contains (e.fromAid,e.toAid)
    | "sw" | "sw_prime" => false
    | _ => true
  let slots := c.entries.filterMap (fun e => e.slots.map Prod.fst)
  checkCohCoverage l {c with entries := c.entries.filter selected} &&
  slots == slots.eraseDups &&
  checkGrid c &&
  (List.range 6).all (fun a => cohWired c a == some true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows
