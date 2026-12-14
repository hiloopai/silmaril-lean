module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Defs

/-! Normalized word operations and one-bit guards. Unique slots use SSA indices.
Data operations share the checked IRSB primitives by lowering. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex

inductive Slot where
  | reg (offset : Nat)
  | unique (id : Nat)

def Slot.read : Slot → Raw.Expr
  | .reg r => .get r 64
  | .unique i => .tmp i

def Slot.write : Slot → Raw.Expr → Raw.Stmt
  | .reg r => .put r
  | .unique i => .wrTmp i

inductive Operand where
  | literal (value : Nat)
  | slot (src : Slot)

def Operand.expr : Operand → Raw.Expr
  | .literal v => .const 64 v
  | .slot s => s.read

inductive Op where
  | IMARK (pc size delta : Nat)
  | abiHint (base : Operand) (len : Nat) (nia : Operand)
  | COPY (dst : Slot) (a : Operand)
  | INT_EQUAL (dst : Slot) (a b : Operand)
  | CBRANCH (target guardTemp : Nat)
  | INT_ADD (dst : Slot) (a b : Operand)
  | INT_SUB (dst : Slot) (a b : Operand)
  | LOAD (unique : Nat) (addr : Operand)
  | STORE (addr value : Operand)

def Op.stmt : Op → Raw.Stmt
  | .IMARK p n d => .mark p n d
  | .abiHint a n b => .abiHint a.expr n b.expr
  | .COPY d a => d.write a.expr
  | .INT_EQUAL d a b => d.write (.op "Iop_CmpEQ64" [a.expr, b.expr])
  | .CBRANCH pc i => .exit (.tmp i) pc "Ijk_Boring" offRIP
  | .INT_ADD d a b => d.write (.op "Iop_Add64" [a.expr, b.expr])
  | .INT_SUB d a b => d.write (.op "Iop_Sub64" [a.expr, b.expr])
  | .LOAD i a => .wrTmp i (.load .le 64 a.expr)
  | .STORE a v => .store .le a.expr v.expr

inductive Terminal where
  | BRANCH (pc : Nat)
  | BRANCHIND (src : Slot)
  | CALL (pc resume : Nat)
  | CALLIND (src : Slot) (resume : Nat)
  | RETURN (src : Slot)

inductive Next where
  | boring (target : Operand)
  | call (target : Operand) (resume : Nat)
  | ret (src : Slot)

def Next.toPCode : Next → Terminal
  | .boring (.literal pc) => .BRANCH pc
  | .boring (.slot s) => .BRANCHIND s
  | .call (.literal pc) k => .CALL pc k
  | .call (.slot s) k => .CALLIND s k
  | .ret s => .RETURN s

def Terminal.toVex : Terminal → Next
  | .BRANCH pc => .boring (.literal pc)
  | .BRANCHIND s => .boring (.slot s)
  | .CALL pc k => .call (.literal pc) k
  | .CALLIND s k => .call (.slot s) k
  | .RETURN s => .ret s

structure Code (α : Type) where
  pc : Nat
  slots : List Nat
  ops : List Op
  last : α

def encode (b : Code Terminal) : Code Next := ⟨b.pc, b.slots, b.ops, b.last.toVex⟩
def decode (b : Code Next) : Code Terminal := ⟨b.pc, b.slots, b.ops, b.last.toPCode⟩

def expand (b : Code Next) : Block :=
  let build := fun target kind resume =>
    Block.mk ⟨b.pc, b.slots, b.ops.map Op.stmt, target, kind, offRIP⟩ resume
  match b.last with
  | .boring a => build a.expr "Ijk_Boring" none
  | .call a k => build a.expr "Ijk_Call" (some k)
  | .ret s => build s.read "Ijk_Ret" none

def pstep (l : Codec.Layout) (b : Code Terminal) (s : Machine) : Except Error Machine := do
  unless l.valid && b.pc == s.guest.rip && b.pc < bitMod 64 do throw .metadata
  let finish := fun f =>
    match b.last with
    | .BRANCH pc => transfer l .jump (.const 64 pc) s.expected f
    | .BRANCHIND src => transfer l .jump src.read s.expected f
    | .CALL pc k => transfer l (.call k) (.const 64 pc) s.expected f
    | .CALLIND src k => transfer l (.call k) src.read s.expected f
    | .RETURN src => transfer l .ret src.read s.expected f
  body l b.slots s.expected finish (b.ops.map Op.stmt)
    (s.guest, [], s.memory)

def pexecute (l : Codec.Layout) (blocks : List (Code Terminal)) :=
  run fun pc s => (lookup Code.pc blocks pc).bind fun b => pstep l b s

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
