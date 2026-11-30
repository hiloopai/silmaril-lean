module

public import Silmaril.X86.Decompile.Region
public import Silmaril.X86.Link.Abi.Defs

/-! # Register-only SysV AMD64 leaf certificates -/

@[expose] public section

namespace Silmaril.X86.PureLeaf

open Silmaril.X86.Decompile (Region)
open Silmaril.X86.Link.Abi (Conv)

/-- The function occupies the suffix of the region starting at `entryOffset`.
The region base is a link-time virtual address. Relocation offsets are
relative to the region. Symbol identity and file provenance are upstream. -/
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

/-- The machine instruction forms implementing one IR operation. Both
register directions implement XOR zeroing with the same flags. -/
def Op.instructions : Op → List Ext.Instr
  | .set (.constant value) => [.movI32 .rax value]
  | .set (.addArg disp) => [.lea .d .rax (Ext.Mem.ofReg .rdi none disp)]
  | .set .zeroWithFlags => [.alu .d .xor (.reg .rax) .rax, .aluR .d .xor .rax (.reg .rax)]
  | .andMask mask => [.aluI8 .d .and (.reg .rax) mask]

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
  if f.abi = .sysv64 ∧ f.relocationOffsets = [] ∧ f.entryOffset < f.region.bytes.length then
    match Ext.decodeAll f.body.length f.body with
    | some code => checkOps code p.ops
    | none => false
  else false

end Silmaril.X86.PureLeaf
