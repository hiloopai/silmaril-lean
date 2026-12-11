module

public import Veir.Interpreter.Basic

@[expose] public section

namespace GhidraReplay.Length
open Veir

def intTy (w : Nat) : TypeAttr := .of IntegerType (.signless w)

def widths : List Nat := [64, 64, 8, 8, 8, 8, 8]

def abi : Array TypeAttr := (widths.map intTy).toArray

/-- Slots 0 through 6 name block arguments. Slot 7+i names operation i's sole result. -/
def slot (b : BlockPtr) (start j : Nat) : ValuePtr :=
  if j < 7 then .blockArgument ⟨b, j⟩ else .opResult ⟨⟨start + (j - 7)⟩, 0⟩

structure Row where
  kind : OpKind OpCode
  types : Array TypeAttr
  inputs : List Nat
  targets : Array BlockPtr := #[]

def kind (op : OpCode) (props : propertiesOf op) : OpKind OpCode := ⟨op, props⟩

def opKind (op : OperationPtr) (c : IRContext OpCode) : OpKind OpCode :=
  ⟨op.getOpType! c, op.getProperties! c (op.getOpType! c)⟩

/-- The parser allocates forward block references just before the terminator. -/
def pointer (start last i : Nat) (tail : List Row) : OperationPtr :=
  ⟨if tail.isEmpty then last else start + i⟩

def first (start last i : Nat) : List Row → Option OperationPtr
  | [] => none
  | _ :: tail => some (pointer start last i tail)

/-- All operation fields consulted by the block interpreter, plus attributes
and region count. The typed kind includes the complete opcode properties. -/
structure OpView where
  ptr : OperationPtr
  kind : OpKind OpCode
  types : Array TypeAttr
  operands : Array ValuePtr
  targets : Array BlockPtr
  next : Option OperationPtr
  regions : Nat
  attrs : DictionaryAttr
  deriving DecidableEq

def readOp (c : IRContext OpCode) (p : OperationPtr) : Option OpView :=
  if p.InBounds c then
    some ⟨p, opKind p c, p.getResultTypes! c, p.getOperands! c, p.getSuccessors! c,
      p.getNextOp! c, p.getNumRegions! c, p.getAttributes! c⟩
  else none

def expectedOps (b : BlockPtr) (start last i : Nat) : List Row → List OpView
  | [] => []
  | row :: rest =>
    ⟨pointer start last i rest, row.kind, row.types, (row.inputs.map (slot b start)).toArray,
      row.targets, first start last (i + 1) rest, 0, ⟨#[]⟩⟩ ::
    expectedOps b start last (i + 1) rest

/-- Read at the certificate's IDs. Comparing the first and every next
pointer, including the final `none`, rules out skipped or extra operations. -/
def readOps (c : IRContext OpCode) (ops : List OpView) : List (Option OpView) :=
  ops.map (fun op => readOp c op.ptr)

structure BlockView where
  ptr : BlockPtr
  types : Array TypeAttr
  firstOp : Option OperationPtr
  next : Option BlockPtr
  ops : List (Option OpView)
  deriving DecidableEq

def readBlock (c : IRContext OpCode) (b : BlockPtr) (ops : List OpView) : Option BlockView :=
  if b.InBounds c then
    some ⟨b, b.getArgumentTypes! c, b.getFirstOp! c, b.getNextBlock! c, readOps c ops⟩
  else none

structure Image where
  fn : Option OpView
  body : Option RegionPtr
  entry : Option BlockPtr
  blocks : List (Option BlockView)
  deriving DecidableEq

end GhidraReplay.Length
