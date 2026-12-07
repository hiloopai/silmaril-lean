module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions

open TypedBranch.Skeleton ExactRf
open Silmaril.Logic.Smt (SE readForms)
open TypedBranch.GuardBinding (natural)

/-- A sparse projection in the original assertion order. Holes are not
renumbered and cannot be used to meet a root check. The captured refs are
independent of the caller's choices of ordinals. -/
structure Capture where
  ast : MemoryAssertions.Capture
  queue : Array (Option Nat)
  commonSlot : Nat
  bindSlot : Nat
  returnSlot : Nat
  destructSlot : Nat
  loadEvent : Nat
  scalar : Nat
  receiver : Nat
  ret : Nat
  converted : Nat

def decodeFields (fields : List SE) : Option Capture := do
  let [.list [.atom "slots", c, b, r, d], .list [.atom "refs", ev, x, y, ret, rhs],
    .list [.atom "queue", .list queue], .list [.atom "sorts", .list ss],
    .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]] := fields | none
  if queue.length > 4096 then none else pure ()
  let q ← queue.mapM fun
    | .atom "hole" => some none
    | term => some <$> natural term
  let ast ← MemoryAssertions.decodePayload (.atom "0") (List.replicate 4 (.atom "0")) [] [] ss ds ts
  if !MemoryAssertions.tablesOk ast || !(q.all fun i => i.all (· < ast.terms.size)) then none else pure ()
  return ⟨ast,q.toArray,← natural c,← natural b,← natural r,← natural d,← natural ev,
    ← natural x,← natural y,← natural ret,← natural rhs⟩

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else pure ()
  let [.list (.atom "lifetime-spine-assertions-v2" :: fields)] ← readForms input.toUTF8.data.toList | none
  decodeFields fields

def atSlot (c : Capture) (slot : Nat) : Option Nat := c.queue[slot]?.join

def commonTree (c : Capture) (rvalName : String) : Tree :=
  eq (ua loaded rvalName [.ref event c.loadEvent])
    (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [.ref vint c.scalar]])

def bindTree (c : Capture) : Tree := eq (.ref vint c.receiver) (.ref vint c.scalar)

def returnTree (c : Capture) : Tree := eq (.ref vint c.ret) (.ref vint c.converted)

/-- On the original ordinal, check the full equality with the separately
captured lowered converter RHS, and check the receiver of its selected tester. -/
def converterMatches (c : Capture) : Bool := Id.run do
  let some (_, [_,yes,no]) := c.ast.app c.converted | return false
  let test := Tree.test vint "specified_Int" [.int] (.ref vint c.receiver)
  return matchesTree c.ast 40 c.converted (ite vint test (.ref vint yes) (.ref vint no))

structure Checked (c : Capture) (rvalName : String) where
  common : Nat
  bind : Nat
  ret : Nat
  commonAt : atSlot c c.commonSlot = some common
  bindAt : atSlot c c.bindSlot = some bind
  retAt : atSlot c c.returnSlot = some ret
  commonExact : matchesTree c.ast 40 common (commonTree c rvalName) = true
  bindExact : matchesTree c.ast 40 bind (bindTree c) = true
  retExact : matchesTree c.ast 40 ret (returnTree c) = true
  converter : converterMatches c = true

def resolve (c : Capture) (i : Nat) : Option {t // atSlot c i = some t} :=
  match atSlot c i with
  | none => none
  | some t => some ⟨t,rfl⟩

def check (c : Capture) (rvalName : String) : Option (Checked c rvalName) := do
  let a ← resolve c c.commonSlot
  let b ← resolve c c.bindSlot
  let r ← resolve c c.returnSlot
  if h : matchesTree c.ast 40 a.val (commonTree c rvalName) = true ∧
      matchesTree c.ast 40 b.val (bindTree c) = true ∧
      matchesTree c.ast 40 r.val (returnTree c) = true ∧ converterMatches c = true then
    let ⟨ha,hb,hr,hc⟩ := h
    some ⟨a.val,b.val,r.val,a.property,b.property,r.property,ha,hb,hr,hc⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions
