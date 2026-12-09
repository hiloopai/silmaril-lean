module

public import Veir.Interpreter.Basic

@[expose] public section

namespace ShortVeir
open Veir

def intTy (w : Nat) : TypeAttr := .of IntegerType (.signless w)

def kind (op : OpCode) (props : propertiesOf op) : OpKind OpCode := ⟨op, props⟩

def opKind (op : OperationPtr) (c : IRContext OpCode) : OpKind OpCode :=
  ⟨op.getOpType! c, op.getProperties! c (op.getOpType! c)⟩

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

structure Block where
  ptr : BlockPtr
  types : Array TypeAttr
  first : Option OperationPtr
  next : Option BlockPtr
  ops : List OpView
  deriving DecidableEq

structure Graph where
  fn : OpView
  region : RegionPtr
  entry : BlockPtr
  blocks : List Block
  deriving DecidableEq

def Matches (c : IRContext OpCode) (b : Block) : Prop :=
  b.ptr.InBounds c ∧ b.ptr.getArgumentTypes! c = b.types ∧
    b.ptr.getFirstOp! c = b.first ∧ b.ptr.getNextBlock! c = b.next ∧
    ∀ o ∈ b.ops, readOp c o.ptr = some o

instance : Decidable (Matches c b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Structural identity only. No execution is required of the submitted context. -/
def Bound (c : IRContext OpCode) (fn : OperationPtr) (g : Graph) : Prop :=
  readOp c fn = some g.fn ∧ fn.getRegion! c 0 = g.region ∧ g.region.InBounds c ∧
    g.region.getFirstBlock! c = some g.entry ∧ ∀ b ∈ g.blocks, Matches c b

instance : Decidable (Bound c fn g) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def ptrTy (space : Nat) : TypeAttr := .of LLVM.PointerType (.mk space)

def loadProps : LoadProperties :=
  ⟨⟨0, .signless 64⟩, false, false, false, false, none, .empty, .empty, .empty, .empty⟩

def storeProps : StoreProperties :=
  ⟨⟨1, .signless 64⟩, false, false, false, none, .empty, .empty, .empty, .empty⟩

end ShortVeir
