module

public import Silmaril.X86.Decompile.Region
public import Silmaril.X86.Link.Abi.Defs

/-! # Register-only SysV AMD64 leaf certificates -/

@[expose] public section

namespace Silmaril.X86.PureLeaf

open Silmaril.X86.Decompile (Region)
open Silmaril.X86.Link.Abi (Conv)

/-- The function occupies the suffix of the region starting at `entryOffset`.
The base is a link-time virtual address or an ET_REL section offset, with
the section address supplied as the bias. Relocation offsets are relative
to the region. Symbol identity and file provenance are upstream. -/
structure FunctionObject where
  region : Region
  entryOffset : Nat
  abi : Conv
  relocationOffsets : List Nat
  deriving Repr

def FunctionObject.body (f : FunctionObject) : List Byte :=
  f.region.bytes.drop f.entryOffset

def FunctionObject.atBias (f : FunctionObject) (bias : Nat) : Region :=
  ⟨bias + f.region.base + f.entryOffset, f.body⟩

def FunctionObject.decode (f : FunctionObject) : Option (List Ext.Instr) :=
  if f.abi = .sysv64 ∧ f.relocationOffsets = [] ∧ f.entryOffset < f.region.bytes.length then
    Ext.decodeAll f.body.length f.body
  else none

/-- An assignment that determines the accumulator without its incoming value. -/
inductive Init where
  | constant (value : BitVec 32)
  | addArg (displacement : BitVec 32)
  | zeroWithFlags
  deriving DecidableEq, Repr

/-- Operations on a 32-bit accumulator. Mask literals are signed bytes. -/
inductive Op where
  | set (value : Init)
  | andMask (mask : BitVec 8)
  deriving DecidableEq, Repr

/-- The first assignment ensures the result depends only on the low 32 bits
of the first integer argument. A single return follows the operations. -/
structure Program where
  first : Init
  rest : List Op
  deriving DecidableEq, Repr

def Program.ops (p : Program) : List Op := .set p.first :: p.rest

/-- A write to EAX zero-extends into the ABI register RAX. Incoming RAX can
have arbitrary high bits, which is why the simulation stores all 64 bits. -/
structure Accumulator where
  rax : Word
  flags : Flags

def Init.eval (init : Init) (arg : BitVec 32) (flags : Flags) : Accumulator :=
  match init with
  | .constant value => ⟨value.setWidth 64, flags⟩
  | .addArg displacement => ⟨(arg + displacement).setWidth 64, flags⟩
  | .zeroWithFlags => ⟨0, Ext.logicFlagsN 0#32⟩

def Op.eval (op : Op) (arg : BitVec 32) (v : Accumulator) : Accumulator :=
  match op with
  | .set init => init.eval arg v.flags
  | .andMask mask =>
    let value := v.rax.setWidth 32 &&& mask.signExtend 32
    ⟨value.setWidth 64, Ext.logicFlagsN value⟩

def evalOps (ops : List Op) (arg : BitVec 32) (v : Accumulator) : Accumulator :=
  ops.foldl (fun current op => op.eval arg current) v

def Program.eval (p : Program) (arg : BitVec 32) (flags : Flags) : Accumulator :=
  evalOps p.rest arg (p.first.eval arg flags)

/-- The 32-bit return value as a function of the ABI argument alone. -/
def Program.result (p : Program) (arg : BitVec 32) : BitVec 32 :=
  (p.eval arg (Ext.logicFlagsN 0#32)).rax.setWidth 32

/-- Writable views of the return register and two SysV scratch registers.
A 32-bit write clears the high half. -/
inductive WriteReg32 where
  | eax | ecx | edx
  deriving DecidableEq, Repr

def WriteReg32.reg : WriteReg32 → Reg
  | .eax => .rax
  | .ecx => .rcx
  | .edx => .rdx

inductive RegisterOp where
  | move32 (dst : WriteReg32) (value : BitVec 32)
  | copy32 (dst : WriteReg32) (src : Reg)
  | move64 (dst : WriteReg32) (value : Word)
  | zero32 (dst : WriteReg32)
  | leaArg (displacement : BitVec 32)
  | andMask (mask : BitVec 8)
  | cmpImm8 (src : Reg) (imm : BitVec 8)
  | cmp64Imm8 (src : Reg) (imm : BitVec 8)
  | selectGe32 (dst : WriteReg32) (src : Reg)
  | moveRax64 (value : Word)
  | cmpReg64 (left right : Reg)
  | setAeAl
  | zeroExtendAl
  deriving DecidableEq, Repr

def Op.toRegisterOp : Op → RegisterOp
  | .set (.constant v) => .move32 .eax v
  | .set .zeroWithFlags => .zero32 .eax
  | .set (.addArg d) => .leaArg d
  | .andMask m => .andMask m

/-- Register and flag effects before RIP advancement. The checker requires a
live CMP for selection, so the fallback for undefined flags is unreachable. -/
def RegisterOp.eval (op : RegisterOp) (s : State) : State :=
  match op with
  | .move32 dst value => s.write dst.reg (value.setWidth 64)
  | .copy32 dst src => s.write dst.reg (((s.read src).setWidth 32).setWidth 64)
  | .move64 dst value => s.write dst.reg value
  | .zero32 dst => { s.write dst.reg 0 with flags := Ext.logicFlagsN 0#32 }
  | .leaArg disp => s.write .rax (((s.read .rdi).setWidth 32 + disp).setWidth 64)
  | .andMask mask =>
    let value := (s.read .rax).setWidth 32 &&& mask.signExtend 32
    { s.write .rax (value.setWidth 64) with flags := Ext.logicFlagsN value }
  | .cmpImm8 src imm =>
    { s with flags := Ext.subFlagsN ((s.read src).setWidth 32) (imm.signExtend 32) }
  | .cmp64Imm8 src imm => { s with flags := Ext.subFlagsN (s.read src) (imm.signExtend 64) }
  | .selectGe32 dst src =>
    let value : BitVec 32 := if (Ext.Cond.ge.eval s.flags).getD false
      then (s.read src).setWidth 32 else (s.read dst.reg).setWidth 32
    s.write dst.reg (value.setWidth 64)
  | .moveRax64 value => s.write .rax value
  | .cmpReg64 left right => { s with flags := Ext.subFlagsN (s.read left) (s.read right) }
  | .setAeAl => Ext.writeByte s .rax (if (Ext.Cond.ae.eval s.flags).getD false then 1 else 0)
  | .zeroExtendAl => Ext.Sz.d.write s .rax (((s.read .rax).setWidth 8).setWidth 32)

def evalRegisterOps (ops : List RegisterOp) (s : State) : State :=
  ops.foldl (fun current op => op.eval current) s

def RegisterOp.instructions : RegisterOp → List Ext.Instr
  | .move32 dst value => [.movI32 dst.reg value]
  | .copy32 dst src => [.mov .d (.reg dst.reg) src]
  | .move64 dst value => [.movabs dst.reg value]
  | .zero32 dst => [.alu .d .xor (.reg dst.reg) dst.reg, .aluR .d .xor dst.reg (.reg dst.reg)]
  | .leaArg disp => [.lea .d .rax (Ext.Mem.ofReg .rdi none disp)]
  | .andMask mask => [.aluI8 .d .and (.reg .rax) mask]
  | .cmpImm8 src imm => [.aluI8 .d .cmp (.reg src) imm]
  | .cmp64Imm8 src imm => [.aluI8 .q .cmp (.reg src) imm]
  | .selectGe32 dst src => [.cmov .d .ge dst.reg (.reg src)]
  | .moveRax64 value => [.movabs .rax value]
  | .cmpReg64 left right => [.alu .q .cmp (.reg left) right]
  | .setAeAl => [.setcc .ae (.reg .rax)]
  | .zeroExtendAl => [.movx false .d .b .rax (.reg .rax)]

def Op.instructions (op : Op) : List Ext.Instr :=
  op.toRegisterOp.instructions

/-- The validated instruction-to-IR relation consumes the entire decoded
body, with a unique near RET at the end. -/
inductive Relates : List Ext.Instr → List Op → Prop where
  | ret : Relates [.ret] []
  | next {i : Ext.Instr} {op : Op} {code : List Ext.Instr} {ops : List Op}
      (head : i ∈ op.instructions) (tail : Relates code ops) :
      Relates (i :: code) (op :: ops)

def checkOps (code : List Ext.Instr) : List Op → Bool
  | [] => decide (code = [.ret])
  | op :: ops =>
    match code with
    | i :: tail => decide (i ∈ op.instructions) && checkOps tail ops
    | [] => false

/-- Reject unsupported metadata and validate the offered program against the
canonical decoding of the exact function suffix. -/
def check (f : FunctionObject) (p : Program) : Bool :=
  match f.decode with
  | some code => checkOps code p.ops
  | none => false

def RegisterOp.allowed (cmpReady : Bool) : RegisterOp → Bool
  | .selectGe32 .. | .setAeAl => cmpReady
  | _ => true

def RegisterOp.cmpAfter (cmpReady : Bool) : RegisterOp → Bool
  | .cmpImm8 .. | .cmp64Imm8 .. | .cmpReg64 .. => true
  | .zero32 .. | .andMask .. => false
  | _ => cmpReady

/-- A live CMP establishes the conditions even if entry flags were
undefined. Every decoded instruction is consumed up to the unique near RET. -/
inductive RegisterRelates : Bool → List Ext.Instr → List RegisterOp → Prop where
  | ret {ready} : RegisterRelates ready [.ret] []
  | next {ready i op code ops}
      (head : i ∈ op.instructions) (allowed : op.allowed ready = true)
      (tail : RegisterRelates (op.cmpAfter ready) code ops) :
      RegisterRelates ready (i :: code) (op :: ops)

def checkRegisterOps (ready : Bool) (code : List Ext.Instr) : List RegisterOp → Bool
  | [] => decide (code = [.ret])
  | op :: ops =>
    match code with
    | i :: tail =>
      decide (i ∈ op.instructions) && op.allowed ready &&
        checkRegisterOps (op.cmpAfter ready) tail ops
    | [] => false

def checkRegisters (f : FunctionObject) (ops : List RegisterOp) : Bool :=
  match f.decode with
  | some code => checkRegisterOps false code ops
  | none => false

end Silmaril.X86.PureLeaf
