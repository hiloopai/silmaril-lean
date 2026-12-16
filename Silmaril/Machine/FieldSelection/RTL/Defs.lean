module

public import Silmaril.Machine.FieldSelection.Defs
public import Silmaril.SSA.GimpleRTL.Defs

/-! GCC expansion of a nullable GIMPLE field access. The full-width DI
test precedes the MEM:SI effect. The two arms share a result pseudo. -/

@[expose] public section
namespace Silmaril.Machine.FieldSelection.RTL
open SSA.Selection SSA.GimpleRTL
open Lean (ToJson FromJson)

/-- GIMPLE PHI coalesced to one SI pseudo. -/
structure Recipe where
  getter : Getter
  merged : Nat
  result : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-- SET reg:SI <- MEM:SI (PLUS:DI base, offset). -/
structure MemSI where
  baseDI : Nat
  offset : Nat
  dstSI : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

structure Plan where
  testDI : Nat
  ifNull : SetSI
  ifLive : MemSI
  join : SetSI
  deriving Repr, DecidableEq, ToJson, FromJson

def Recipe.expand (r : Recipe) : Plan where
  testDI := r.getter.base
  ifNull := (Assign.copy r.merged (.imm r.getter.fallback)).expand
  ifLive := ⟨r.getter.base, r.getter.offset, r.merged⟩
  join := (Assign.copy r.result (.reg r.merged)).expand

/-- Recover a getter only when the address, both destinations and join
operand all match. No equivalence oracle is needed. -/
def Plan.recover? (t : Plan) : Option Recipe :=
  recognize Recipe.expand (match t.ifNull.rhs with
    | .atom (.imm k) => some ⟨⟨t.testDI, t.ifLive.offset, k⟩, t.ifNull.dst, t.join.dst⟩
    | _ => none) t

def Plan.arm (t : Plan) (i : Input) (isNull : Bool) : Option Packet :=
  if isNull then some ⟨t.ifNull.step i.si, none⟩
  else (loadSI i.mem (i.di t.ifLive.baseDI) t.ifLive.offset).map (Packet.put i.si t.ifLive.dstSI)

/-- Execute the actual SET at the join on the post-arm register file. -/
def Plan.run (t : Plan) (i : Input) (fuel : Nat) : Option Packet :=
  (diamond (i.di t.testDI) (t.arm i) fun _ s => { s with si := t.join.step s.si }).run fuel .entry

def Plan.observe (t : Plan) (i : Input) (fuel : Nat) : Option Observation :=
  (t.run i fuel).map (Packet.project t.join.dst)

end Silmaril.Machine.FieldSelection.RTL
