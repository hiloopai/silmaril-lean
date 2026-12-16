module

public import Silmaril.Machine.FieldSelection.Defs
public import Silmaril.SSA.SelectionDAG.Defs

/-! Fold an address into a selected load and export its value to a
predecessor-specific PHI input. The seed uses the existing DAG selector. -/

@[expose] public section
namespace Silmaril.Machine.FieldSelection.DAG
open SSA.Selection
open Lean (ToJson FromJson)

structure Recipe where
  getter : Getter
  defaultReg : Nat
  loadedReg : Nat
  result : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Block-local SDValue reference. -/
structure Port where
  node : Nat
  index : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Live block with entry (0), folded load (1), register copy (2)
and exit. The copy consumes both results of the load. -/
structure Wires where
  loadChain : Port
  copyValue : Port
  copyChain : Port
  root : Port
  deriving Repr, DecidableEq, ToJson, FromJson

def ordered : Wires := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩

structure Load where
  base64 : Nat
  offset : Nat
  dst32 : Nat
  wires : Wires
  deriving Repr, DecidableEq, ToJson, FromJson

structure Plan where
  seed : SSA.SelectionDAG.DAG SSA.SelectionDAG.MachineOp
  test64 : Nat
  load : Load
  fromNull : Nat
  fromLive : Nat
  result : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def seed (k : Literal) (dst : Nat) : SSA.SelectionDAG.DAG SSA.SelectionDAG.Op :=
  ⟨[.constant k, .copyToReg 0 1 dst], 2, none⟩

def Recipe.select (r : Recipe) : Plan where
  seed := (seed r.getter.fallback r.defaultReg).select
  test64 := r.getter.base
  load := ⟨r.getter.base, r.getter.offset, r.loadedReg, ordered⟩
  fromNull := r.defaultReg
  fromLive := r.loadedReg
  result := r.result

/-- Reconstruct parameters and check every node, port and PHI input. -/
def Plan.recover? (t : Plan) : Option Recipe :=
  recognize Recipe.select (match t.seed.nodes with
    | .constant k :: _ =>
      some ⟨⟨t.test64, t.load.offset, k⟩, t.fromNull, t.fromLive, t.result⟩
    | _ => none) t

/-- Load and export only on the live edge and only with intact chain and data edges. -/
def Plan.arm (t : Plan) (i : Input) (s : Regs) (isNull : Bool) : Option Packet :=
  if isNull then some ⟨s, none⟩
  else if t.load.wires = ordered then
    (loadSI i.mem (i.di t.load.base64) t.load.offset).map (Packet.put s t.load.dst32)
  else none

def Plan.merge (t : Plan) (isNull : Bool) (s : Packet) : Packet :=
  let incoming := if isNull then t.fromNull else t.fromLive
  { s with si := write s.si t.result (s.si incoming) }

/-- Execute the seed in the entry block, then the diamond with its edge-indexed PHI. -/
def Plan.run (t : Plan) (i : Input) (fuel : Nat) : Option Packet :=
  (SSA.SelectionDAG.execute t.seed i.si).bind fun s =>
    (diamond (i.di t.test64) (t.arm i s) t.merge).run fuel .entry

def Plan.observe (t : Plan) (i : Input) (fuel : Nat) : Option Observation :=
  (t.run i fuel).map (Packet.project t.result)

/-- The live path also writes the fallback before defining the loaded register. -/
def Recipe.image (r : Recipe) (i : Input) (o : Observation) : Packet :=
  if i.di r.getter.base = 0 then install i.si r.defaultReg r.result o
  else install (write i.si r.defaultReg r.getter.fallback.bits) r.loadedReg r.result o

end Silmaril.Machine.FieldSelection.DAG
